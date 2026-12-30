#!/usr/bin/env python3
"""Exact arithmetic checks for S1–S9, independent of gauge sampling."""
from fractions import Fraction as Q
from itertools import product


def exponents():
    p, q = Q(49, 50), Q(99, 100)
    assert q-p == Q(1, 100)
    assert 4*(1-p) - Q(1, 10) == -Q(1, 50)   # packing
    assert q-1 < 0                           # s t R²
    assert Q(1, 20) - Q(1, 10) < -Q(1, 25)   # derivative
    assert Q(1, 10) + 2*(Q(1, 20) - Q(1, 10)) == 0
    # With M=2^256, log_M(N^0.1) is < 5% of log_2(N)/100.
    assert Q(1, 2560) < Q(1, 2000)


def growth():
    cases = 0
    for jumps in product(range(4), repeat=7):
        masses = [Q(1, 16)]
        for jump in jumps:
            masses.append(masses[-1]*(1+jump))
        bad = sum(hi > 2*lo for hi, lo in zip(masses[1:], masses))
        assert masses[-1] >= 2**bad*masses[0]
        cases += 1
    return cases


def seeds():
    cases = 0
    for spectrum in product((Q(), Q(1, 80), Q(1, 4), Q(1)), repeat=6):
        b = sum(spectrum)
        if not b:
            continue
        kept = [x for x in spectrum if x >= b/(4*len(spectrum))]
        assert sum(kept) >= 3*b/4
        # S7 image projection discards at most a quarter more.
        assert 3*sum(kept)/4 >= 9*b/16 > b/2
        cases += 1
    return cases


# Real symmetric 2 by 2 matrices encoded by (a11,a12,a22).
def inv(a):
    x, y, z = a
    d = x*z-y*y
    assert d > 0 and x > 0
    return z/d, -y/d, x/d


def mean(a, b):
    return tuple((x+y)/2 for x, y in zip(a, b))


def above(a, b):
    x, y, z = [u-v for u, v in zip(a, b)]
    return x >= 0 and z >= 0 and x*z >= y*y


def harmonic():
    # K_i = G + r_i r_i^T + epsilon I. Include singular G, distinct
    # noncommuting updates, and verify the averaged inverse domination.
    cases = unequal = 0
    for g in ((Q(1, 8), Q(1, 8), Q(1, 8)), (Q(1, 4), Q(), Q(1, 8))):
        def update(x, y):
            return (g[0]+x*x+Q(1, 32), g[1]+x*y, g[2]+y*y+Q(1, 32))
        for coord in product((Q(), Q(1, 4), Q(-1, 3)), repeat=4):
            a, b = update(*coord[:2]), update(*coord[2:])
            assert above(a, g) and above(b, g)
            h = inv(mean(inv(a), inv(b)))
            assert above(h, g) and above(mean(a, b), h)
            assert above((1, 0, 1), h)
            unequal += (a[0]-a[2])*b[1] != (b[0]-b[2])*a[1]
            cases += 1
    assert unequal > 0
    return cases, unequal


if __name__ == '__main__':
    exponents()
    print("S1-S9 powers passed, growth chains", growth(), "seed restrictions", seeds())
    print("Harmonic tests and noncommuting subset", harmonic())
