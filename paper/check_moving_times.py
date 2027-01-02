#!/usr/bin/env python3
"""Rational checks of the propagator estimate and the grouped time projections."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_time_separation import hs2, fourth


def constants():
    assert (128+Q(16, 240))/2 <= 65
    assert 8*65 == 520 and 520*2*5//2 == 2600
    assert 4*Q(19, 25) > 1 and Q(3, 4)/70 >= Q(1, 100)
    assert Q(1, 4)+4*10 < 49
    assert 140**2+4*400**2 < 1024**2
    assert 2600*1024+2*1024+100 <= 2**22


def window():
    # The extremal edge is on an axis of the maximum norm.
    edges = 0
    for n in range(16, 129):
        def chi(z):
            return max(0, min(1, 2-Q(8*abs(z), n)))
        for w, sign in product(range(-n, n+1), (-1, 1)):
            a, b = chi(w), chi(w+sign)
            if a != b:
                assert Q(n, 16) <= abs(w)
                assert abs(a-b) <= Q(128*abs(w), n*n)
            if a or b:
                assert -n < 2*w < n and -n < 2*(w+sign) < n
            assert 1-a <= Q(8*abs(w), n)
            edges += 1
    print(f"PASS {edges} signed cutoff edges")


def compare_resolvents():
    # The lift is linear but not multiplicative. Left multiplication
    # must pass through the resolvent on the correct side.
    h = sp.Matrix([[3, 2-sp.I], [2+sp.I, -3]])
    x = sp.Matrix([[1, 2], [2, -1]])
    y = sp.Matrix([[2, sp.I], [-sp.I, -2]])
    f = sp.Matrix([[3, 1-sp.I], [0, 2]])
    def lift(a):
        return a + y*a*y
    assert h*lift(f) != lift(x*f) and lift(x*f) != lift(x)*lift(f)
    for t in (-3, -1, 0, 1, 3):
        r = (h-sp.I*t*sp.eye(2)).inv()
        a = (x-sp.I*t*sp.eye(2)).inv()*f
        assert (r*lift(f)-lift(a)+r*(h*lift(a)-lift(x*a))).expand().is_zero_matrix


def group_times():
    count = 0
    for n in (7, 8, 11, 12):
        def dist(x, y):
            return min((x-y) % n, (y-x) % n)
        unit = sp.eye(n)
        x = sp.Matrix(n, n, lambda i, j: (i*i+3*j+6*i*j) % 7 - 3)
        s = (x-x.T)/3
        m = sp.Rational(1, 3)
        b = (unit+m*s).inv()
        a = s*b
        for r, length in ((1, 2), (2, 2), (2, 3)):
            intervals = [range(i, min(n, i+length)) for i in range(0, n, length)]
            removed = [sorted({j for i in block for j in range(n) if dist(i, j) <= r})
                       for block in intervals]
            mul = max(sum(i in g for g in removed) for i in range(n))
            assert mul <= 4+ceil(Q(2*r+1, length))
            out = ref = err = 0
            for block, g in zip(intervals, removed):
                for i in block:
                    for j in range(n):
                        if j not in g:
                            assert dist(i, j) > r
                        if dist(i, j) > r+length:
                            assert j not in g
                R = unit[block, :]
                P = unit[g, :].T*unit[g, :]
                rows = b[g, :]
                J = rows.H*(rows*rows.H).inv()*rows
                assert J*J == J and J.H == J and J.trace() == P.trace()
                assert R*a*(unit-J) == R*s*(unit-P)*b*(unit-J)
                assert fourth(P-J) == 2*fourth(P*(unit-J))
                out += hs2(R*a*(unit-P))
                ref += hs2(R*s*(unit-P))
                err += hs2(R*a*(J-P))
                count += 1
            assert err**2 <= 2*mul*m**4*fourth(a)**2
            assert out-ref-err <= 0 or (out-ref-err)**2 <= 4*ref*err
    print(f"PASS {count} grouped projections including the final short interval")


if __name__ == "__main__":
    constants()
    window()
    compare_resolvents()
    group_times()
