"""Check undivided filtered Pfaffians through zero pairs and odd regions."""
from itertools import combinations
from math import prod
from pathlib import Path
import sys

import sympy as sp

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "continuum_20261124"))
from verify_all_slabs import pfaffian


def check_residual(singular, residual):
    pair = sp.Matrix([[0, 1], [-1, 0]])
    size = 2*len(singular)
    bare = sp.diag(*(s*pair for s in singular))
    short = sp.diag(*(-(1-r)*pair/s if s else sp.zeros(2)
                      for s, r in zip(singular, residual)))
    # Rational orthogonal rotations mix different skew pairs.
    frame = sp.eye(size)
    for i, j in ((0, 2), (1, 5), (3, 4)):
        rotation = sp.eye(size)
        rotation[i, i] = rotation[j, j] = sp.Rational(3, 5)
        rotation[i, j] = -sp.Rational(4, 5)
        rotation[j, i] = sp.Rational(4, 5)
        frame = rotation*frame
    bare = frame*bare*frame.T
    short = frame*short*frame.T
    assert frame.det() == 1
    for count in range(0, size+1, 2):
        for slots in combinations(range(size), count):
            select = sp.eye(size)[list(slots), :]
            bordered = bare.row_join(select.T).col_join(
                (-select).row_join(-short.extract(slots, slots)))
            expected = 0
            for pairs in combinations(range(size//2), count//2):
                cols = [k for i in pairs for k in (2*i, 2*i+1)]
                weight = prod(residual[i] if i in pairs else s
                              for i, s in enumerate(singular))
                expected += (-1)**len(pairs)*weight*frame.extract(slots, cols).det()
            assert pfaffian(bordered) == expected


def check_odd_regions():
    # Four odd regions of sizes 3,1,3,1. Every short-only pair is internal.
    short = sp.zeros(8)
    for start in (0, 4):
        for i, j in combinations(range(start, start+3), 2):
            short[i, j] = i+j+1
            short[j, i] = -short[i, j]
    residual = sp.zeros(8)
    for i, j in ((0, 3), (1, 5), (2, 7), (4, 6), (5, 7), (2, 4)):
        residual[i, j] = 1+i
        residual[j, i] = -residual[i, j]
    # A polynomial of degree at most four is recovered exactly from five values.
    t = sp.Symbol("t")
    polynomial = sp.Poly(sp.interpolate([(z, pfaffian(short+z*residual))
                                         for z in range(5)], t), t)
    assert polynomial.nth(0) == polynomial.nth(1) == 0 and polynomial.nth(2) != 0
    assert 2*sp.sqrt(20) < 11  # (sqrt(5/8)+1/sqrt(32))^2 < 1


def check_clipped_budget():
    s = sp.Rational(1, 2)
    low = s/3
    high = 4*s
    for spectrum in ((0, low, s, 2*s, high), (0, 0, 0, s, s), (high,)*5):
        pairs = range(len(spectrum))
        common = max(s**j * max(prod(spectrum[i] for i in pairs if i not in selected)
                                  for selected in combinations(pairs, j))
                     for j in range(len(spectrum)+1))
        assert common == prod(max(s, x) for x in spectrum)
        soft = sum(1 for x in spectrum if x < s)
        for u in (sp.Rational(3, 2), sp.Integer(2), sp.Integer(4)):
            larger = prod(max(u*s, x) for x in spectrum)
            assert larger >= u**soft*common
            for power in (1, 2, 3):
                alpha = u**(-power)
                for h in (1, 2, 3, 4, 5):
                    chord = alpha**h*common + (1-alpha**h)*(larger-common)/(u**h-1)
                    assert common*alpha**max(0, h-soft) <= chord


if __name__ == "__main__":
    for singular, residual in (
            ((2, 3, 5), (sp.Rational(1, 3), 0, sp.Rational(1, 9))),
            ((0, 3, 5), (1, 0, sp.Rational(1, 9))),
            ((0, 0, 5), (1, 1, sp.Rational(1, 9))),
            ((0, 0, 0), (1, 1, 1))):
        check_residual(singular, residual)
    check_odd_regions()
    check_clipped_budget()
    print("128 exact rotated undivided coefficients; four odd regions require two residual pairs; 135 clipped-budget bounds.")
