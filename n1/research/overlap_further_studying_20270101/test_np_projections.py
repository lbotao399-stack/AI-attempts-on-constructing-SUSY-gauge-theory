"""Finite mixing, charge normalization and subtraction tests on synthetic data."""
from fractions import Fraction as Q
from itertools import product as cases
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, eye, matrix, product
from lift_ranks import transpose
from physical_projections import coefficients, connected, output, pair


def test_product(p, xscale, yscale, zscale, m):
    c = matrix([[m, m+1, 1], [0, Q(1, m), Q(-1, m)]])
    d = matrix([[0, 1, 2], [Q(1, m), m, m+1]])
    a, b = matrix([[2], [xscale]]), matrix([[-9], [yscale]])
    x, y = coefficients(c, a), coefficients(d, b)
    assert product(c, x) == a and product(d, y) == b
    # Lower output plus an incoming direction, an oblique spin complement
    # and the detected line. All three unwanted amplitudes vary with m.
    lower = matrix([[1], [1], [0], [0]])
    incoming = matrix([[1], [-1], [0], [0]])
    complement = matrix([[0], [0], [1], [1]])
    z = matrix([[0], [0], [1], [0]])
    sym = eye(4)
    sym[2][3], sym[3][3] = -1, 0
    assert product(sym, sym) == sym
    base = matrix([[0, 0], [0, p]])
    junk = matrix([[m**7, m**3], [-m**2, 17]])
    t = []
    for i in range(4):
        f = add([[z[i][0]*v for v in r] for r in base], junk,
                lower[i][0]+m*incoming[i][0]+m*m*complement[i][0])
        t.append(product(product(transpose(c), f), d))
    u = pair(t, x, y)
    line = [[zscale*t[0]] for t in z]
    assert output(u, lower, sym, incoming, line) == Q(p*xscale*yscale, zscale)


def check():
    count = 0
    for p, a, b, c, m in cases([0, 3, -5], [-1, 7], [2, -11], [-2, 9],
                                [3, 17, 10**6]):
        test_product(p, a, b, c, m)
        count += 1
    for a, b, w in cases([0, -3, 19], repeat=3):
        raw = 31+a*3+b*7+a*b*w+11*w
        assert connected(raw, 7+a*w, 3+b*w, a, b, 11+a*b, w) == 31
    # Base kX=2, kZ=-3, kC=5, v=4, p=-6, u=3, g=-5.
    for sx, sy, su, sz, sc, sv, ss in cases([Q(-2), Q(3)], repeat=7):
        kx, kz, kc = 2*sy/sx, -3*sv/sz, 5*su/sc
        p, u, v, g = -6*sx**2/sz, 3*ss*sc/sz, 4*sy*sx/sv, -5*ss*su/sv
        assert kz == p*kx/v and kc == g*kz/u
    print(count, "projections, 27 scalar subtractions and 128 line changes passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
