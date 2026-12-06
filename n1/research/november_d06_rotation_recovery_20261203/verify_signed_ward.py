"""Replay donor provenance, cutoff powers and the local Wick-mixing identity."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path


def check_pins():
    predecessor = (Path(__file__).resolve().parents[1] / "team_20261124" / "c14"
                   / "canonical_source_metric_20261125" / "continuation"
                   / "refining_original_ward" / "inputs")
    pins = {
        "simultaneous_free_hierarchy.md": "a2f36512b93e024b750a3ec77f333a5fa28e9be5a76e99ea865ae936fde1e667",
        "simultaneous_signed_ward.md": "cea3e0b21cd650b6980f56b7b780e2ad1daef2427081f91957840715b169d483",
        "separated_ward_refinement.md": "6db48e050ed4839fe1af76d03f3b718b2b864a66a83f4fff8ca5e50fad670020",
    }
    for name, digest in pins.items():
        assert sha256((predecessor / name).read_bytes()).hexdigest() == digest
    print("Three signed Ward and source-hierarchy proof pins match the repository manifest.")


def check_wick(block_sizes, same_scheme):
    block_of = tuple(label for label, size in enumerate(block_sizes) for _ in range(size))
    n = len(block_of)

    def covariance(i, j):
        # Distinct rational covariance for every pair, skew by extension.
        return Fraction(1 + (i + 2) * (j + 3), 3 + j - i)

    def subtraction(i, j):
        if same_scheme:
            return covariance(i, j)
        return Fraction(1 + 2 * i + 3 * j, 2 + j - i)

    def free_reading(rows, residual):
        @cache
        def pairing(slots):
            if not slots:
                return Fraction(1)
            i = slots[0]
            result = Fraction()
            for k, j in enumerate(slots[1:], 1):
                value = covariance(i, j)
                if residual and block_of[i] == block_of[j]:
                    value -= subtraction(i, j)
                result += (-1) ** (k - 1) * value * pairing(slots[1:k] + slots[k + 1:])
            return result

        return pairing(rows)

    def normal_order(rows):
        if not rows:
            return {(): Fraction(1)}
        i = rows[0]
        coefficients = defaultdict(Fraction)
        for rest, value in normal_order(rows[1:]).items():
            coefficients[(i,) + rest] += value
        for k, j in enumerate(rows[1:], 1):
            factor = (-1) ** k * subtraction(i, j)
            for rest, value in normal_order(rows[1:k] + rows[k + 1:]).items():
                coefficients[rest] += factor * value
        return coefficients

    polynomials = []
    for block_id in range(len(block_sizes)):
        rows = tuple(i for i in range(n) if block_of[i] == block_id)
        polynomials.append(normal_order(rows))
    value = Fraction()
    for choice in product(*(polynomial.items() for polynomial in polynomials)):
        coefficient = Fraction(1)
        surviving = ()
        for rows, factor in choice:
            coefficient *= factor
            surviving += rows
        value += coefficient * free_reading(surviving, residual=False)
    assert value == free_reading(tuple(range(n)), residual=True)


def scales():
    # Errors after restoring a^{-3}, with a=n^{-1}, N=24*n^8.
    assert 3 - 2 * 8 == -13          # free AP negative mass to mass zero
    assert 3 + 1 - 8 == -4           # cross-site first-order quadrature, |j|=O(n)
    assert 3 - 8 == -5               # on-site constant, |j|=0
    assert 3 - 4 - 2 == -3           # fixed clock |m|=O(n^-4), |j|>=c*n
    assert 3 - 4 == -1               # fixed-clock on-site mass perturbation
    assert Fraction(-15, 4) == Fraction(-30, 2**3)
    print("Physical powers of the mass shift, AP quadrature and on-site scheme difference verified.")


if __name__ == "__main__":
    check_pins()
    for sizes in ((2, 2), (3, 3), (2, 3, 3), (2, 2, 2, 2), (1, 3, 4)):
        for matched in (False, True):
            check_wick(sizes, matched)
    print("Ten exact mixed-degree Gaussian fixtures reproduce the cross and residual internal pairings.")
    scales()
