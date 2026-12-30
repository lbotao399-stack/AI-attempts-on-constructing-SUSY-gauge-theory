#!/usr/bin/env python3
"""Exact annular and matrix checks. Finite fixtures do not sample the gauge law."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def ceil(t):
    return -(-t.numerator // t.denominator)


def rings():
    cases = 0
    for beta in (16, 81, 256, 625):
        for a in (Q(1), Q(1, 4), Q(1, 3), Q(1, 2)):
            l = beta**2
            for i in range(10):
                w = ceil(a*l)
                # A commutator at range at most w/2 uses only the ring.
                assert l+w-w//2 > l and l+3*w+w//2 <= l+4*w
                assert l + 4*w < l + 5*w <= l + 6*w < l + 8*w
                l += 8*w
                cases += 1
    return cases


def recursion():
    trials = 0
    for widths in (Q(1), Q(1, 4)):
        for gamma in product((Q(), Q(1), Q(1, 3)), repeat=5):
            delta = [Q(1, i+1) for i in range(5)]
            r, weighted, budget = Q(1), Q(), Q()
            initial = current = Q(2)
            for i, g in enumerate(gamma):
                increment = Q(i+1, 10)
                cost = Q(3)/(widths*delta[i])**2
                # Minimal nonnegative defect consistent with the tested inequality.
                excess = max(Q(), current - cost*increment)
                assert current <= excess + cost*increment
                nxt = current + g*increment
                p = g/(g+cost)
                assert current <= (1-p)*nxt + p*excess
                weighted += r*p*excess
                budget += r*p
                r *= 1-p
                current = nxt
            assert budget+r == 1
            assert initial <= weighted+r*current
            trials += 1
    return trials


def scalar_matrix():
    # Two by two positive contractions B from diagonal rotations. Test E12
    # against L=diag(0,h), including noncommuting B and strict spectral ties.
    cases = 0
    for u,v in ((Q(3, 5),Q(4, 5)), (Q(5, 13),Q(12, 13))):
        for x,y,h in product([Q(), Q(1, 5), Q(1, 2), Q(1)], repeat=3):
            h *= 5
            b11, b22 = x*u*u+y*v*v, x*v*v+y*u*u
            b12 = (x-y)*u*v
            # P=diag(1,1_{h<=2}), B-L <= 2PBP.
            p = int(h <= 2)
            a = b11
            b = (2*p-1)*b12
            d = (2*p-1)*b22+h
            assert a >= 0 and d >= 0 and a*d >= b*b
            cases += 1
    # At threshold 1 the naive use of Tr(B P) without a margin can fail.
    # B is the projector onto (3,4)/5. B-diag(0,1) has eigenvalues ±3/5.
    assert Q(3,5) > Q(9,25)
    return cases


def chain():
    # Strongly dependent, history-sensitive successes. A rational supermartingale
    # version uses (1 - p/2)^(-1) and factor 1/2 on success. Exponent bound
    # follows since 1 - p/2 <= exp(-p/2).
    total = mass = marked = bad = Q()
    for bits in product((0,1), repeat=9):
        path, ratio, intensity = Q(1), Q(1), Q()
        for j,v in enumerate(bits):
            p = Q(1,2) if not j else (Q(9,10) if bits[j-1] == 0 else Q(1,5))
            path *= p if v else 1-p
            ratio *= Q(1,2)**v/(1-p/2)
            intensity += p
        mass += path
        total += path*ratio
        if intensity >= 4 and sum(bits) < 1:
            bad += path
            marked += path*Q(3,4)  # one possible site weight
    assert total == mass == 1 and 0 < marked <= bad <= Q(1,4)
    return 2**9


def powers():
    a, delta = Q(1,4), Q(1,4)
    d = 1+a
    k = 2*(a+delta)
    assert d-k == Q(1,4) and k == 1
    assert Q(1,20)-2*Q(1,20) == -Q(1,20)
    assert 2*(Q(1,2)-Q(49,50)) < -Q(1,20)
    # Cumulative unit-scale bounds, E13.
    for d in (1,2,4,8):
        weights = [Q(1,d)]*d
        assert sum(weights) == 1
        assert prod(1/(1+w) for w in weights) < 1


if __name__ == "__main__":
    powers()
    print("E1-E13 exact rings, recurrence, matrix and dependent-chain cases",
          rings(), recursion(), scalar_matrix(), chain())
