"""Exact thermal band, mass expansion, and complementary Pfaffian controls."""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import runpy

import sympy as sp


def thermal_band():
    # H0(p) = w + i gamma.sin(p).  For the literal overlap,
    # s(1-s) = sum sin^2(p) / (4 H(p)^2) even when w is negative.
    spatial = (1, 0, -1, 0)
    temporal = (1, -1, -1, 1)  # cos(p4) in units 1/sqrt(2)
    sectors = Counter((sum(mom), mom.count(0), sign)
                      for mom in product(spatial, repeat=3) for sign in temporal)
    total = 0
    band = 0
    for (cosine_sum, nonzero_sines, sign), multiplicity in sectors.items():
        w = 3 - cosine_sum - sign * sp.sqrt(2) / 2
        sine_squared = sp.Rational(1, 2) + nonzero_sines
        contribution = sp.radsimp(sine_squared / (4 * (w**2 + sine_squared)))
        total += multiplicity * contribution
        if contribution >= sp.Rational(255, 256**2):
            band += multiplicity
    assert sum(sectors.values()) == 4**4
    assert total / 4**4 >= sp.Rational(81, 9800) and 64 * band >= 4**4
    assert 81 * 128 > 9800 and 3 * 32**2 == 12 * 256
    print(f"Free thermal 4^4 band: {12 * band} of {12 * 4**4} spin-colour-site modes.")


def hard_remainder():
    y = sp.symbols("y", nonnegative=True)
    for degree in range(1, 9):
        truncation = sum((-1)**(i - 1) * y**i / i for i in range(1, degree + 1))
        derivative = sp.diff(sp.log(1 + y) - truncation, y)
        assert sp.cancel(derivative - (-1)**degree * y**degree / (1 + y)) == 0
        assert truncation.subs(y, 0) == 0
    m, n, mass = sp.symbols("m N M", positive=True)
    remainder = 3 * n**4 * (511 * m**2)**3 / 3
    assert sp.cancel(remainder.subs(m, mass/n) - 511**3 * mass**6 / n**2) == 0
    print("Eight signed Taylor remainder identities and the physical two-trace power passed.")


def source_minors():
    packet = Path(__file__).resolve().parent
    pf = runpy.run_path(str(packet / "axial_continuation_check.py"))["pfaffian"]
    blocks = ((0, 0, sp.Rational(1, 27), 1),
              (sp.Rational(1, 81), sp.Rational(1, 9), sp.Rational(4, 9), 1))
    # A rational orthogonal reflection mixes every coordinate of every pair.
    vector = sp.Matrix([1, 2, -1, 3, -2, 1, -3, 2])
    change = sp.eye(8) - 2 * vector * vector.T / vector.dot(vector)
    assert change * change.T == sp.eye(8)
    pair = sp.Matrix([[0, 1], [-1, 0]])
    count = 0
    for values in blocks:
        skew = sp.diag(*(s * pair for s in values))
        mixed = change * skew * change.T
        spectrum = [s for s in values for _ in range(2)]
        for degree in (0, 2, 4, 6, 8):
            sharp_squared = sp.prod(spectrum[degree:])
            assert pf(skew[degree:, degree:])**2 == sharp_squared
            for subset in combinations(range(8), 8 - degree):
                assert pf(mixed.extract(subset, subset))**2 <= sharp_squared
                count += 1
            for width in (3, 9, 27):
                inverse = sp.Rational(1, width)
                capped_squared = sp.prod(max(s, inverse) for s in spectrum[:degree]) * sharp_squared
                for remaining in range(0, degree + 1, 2):
                    assert inverse**remaining * sp.prod(spectrum[remaining:]) <= capped_squared
                root = sp.sqrt((1 - inverse) / 2)
                expanded = sum(comb(degree, i) * root**i for i in range(0, degree + 1, 2))
                assert sp.expand(((1 + root)**degree + (1 - root)**degree) / 2 - expanded) == 0
    print(f"{count} mixed complementary Pfaffians, all sharp basis cases and contact sums passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    thermal_band()
    hard_remainder()
    source_minors()
