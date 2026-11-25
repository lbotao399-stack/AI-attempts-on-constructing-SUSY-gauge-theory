"""Integer midpoint certificate for the original Wilson spin-pair minor."""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

quadrature = run_path(str(Path(__file__).with_name("verify_canonical_pressure_radii.py")))
SCALE = quadrature["SCALE"]
cosines = quadrature["cosines"]
symbols = quadrature["symbols"]


def main():
    n = 8
    sites = n**4
    angles = cosines(2 * n)[1::2]
    lower_w = [SCALE - hi for _, hi in angles]
    lower_sine_sq = [SCALE**2 - max(abs(lo), abs(hi))**2 for lo, hi in angles]

    def lower_values():
        for x, y, z in product(lower_w, repeat=3):
            base = SCALE**2 + 4*SCALE*(x+y+z) + 2*(x*y+x*z+y*z)
            for sine_sq in lower_sine_sq:
                yield base + sine_sq

    total = prod(lower_values())
    # The separate fully saturated lower bound at the same midpoint grid.
    upper_w = [SCALE - lo for lo, _ in angles]
    saturated = prod(value**count for count, value in symbols(upper_w))
    assert saturated * 49729**(4*sites) < (SCALE**2 * 100000**4)**sites

    error = 3*Fraction(2, 3)**(2*n)/n + 2*Fraction(1, 5)**n/n
    assert error < Fraction(1, 1600)
    lower_ratio = Fraction(49729, 100000)**8 * Fraction(1599, 1600)
    target = Fraction(5001, 10000)**4
    assert total * (lower_ratio.numerator * target.denominator)**sites > (
        SCALE**2 * lower_ratio.denominator * target.numerator)**sites
    print("Wilson canonical zero-pressure radius > 5001/10000")


if __name__ == "__main__":
    main()
