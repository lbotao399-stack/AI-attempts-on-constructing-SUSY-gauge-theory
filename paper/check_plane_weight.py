#!/usr/bin/env python3
"""Two-gluing energy, finite strip and exact temporal traces in plane-weight.md."""

from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_holonomy import S, cosine, lift


def trace_difference(n, j, a, b):
    """Laurent expansion of (a+b*(z+1/z))^j, with both thermal signs."""
    terms = {0: Q(1)}
    for k in range(j+1):
        diff = 2*n*sum(v for r, v in terms.items() if r % (2*n) == n)
        if k < n:
            assert diff == 0
        elif k == n:
            assert diff == 4*n*b**n
        else:
            assert diff > 0
        current = terms
        terms = {r: a*current.get(r, 0) + b*(current.get(r-1, 0) + current.get(r+1, 0))
                 for r in range(-k-1, k+2)}
    return diff


def energy(n):
    """Direct oriented mode sum and an independent fixed-order trace test."""
    shift = 16//n
    delta = lift(0)
    first = lift(0)
    for p in product(range(n), repeat=3):
        c = [cosine(shift*(2*i+1)) for i in p]
        d = 3-sum(c)
        s = sum(1-x*x for x in c)
        assert d.lo > 0
        for t in range(n):
            anti, periodic = cosine(shift*(2*t+1)), cosine(shift*2*t)
            x = 1+d*d+s
            r, w = x-2*d*anti, x-2*d*periodic
            delta += 4*(r.root()-w.root())
            first += 4*((1-w/49)**n-(1-r/49)**n)
    assert delta.lo > 0 and delta.hi <= 12*n**3*S
    coef = comb(2*n, n)
    lower = first*7*coef/(4**n*(2*n-1))
    assert delta.lo > lower.hi and lower.lo > 0
    assert delta.hi*49**n <= 42*n**4*48**n*S
    if n == 2:
        closed = 32*(2*lift(13).root()-lift(7).root()-lift(19).root())
        assert max(delta.lo, closed.lo) <= min(delta.hi, closed.hi)
        # c=0,0 and c=1,-1 on every spatial mode, d=3 and s=3.
        exact = 4*8*trace_difference(2, 2, Q(36, 49), Q(3, 49))
        assert first.lo*exact.denominator <= S*exact.numerator <= first.hi*exact.denominator
    print(f"N={n}: 0 < {delta.lo*10**12//S}/10^12 <= energy difference "
          f"<= {-(-delta.hi*10**12//S)}/10^12")


def check_strip():
    # Exact nearest-neighbor example with two reflected halves. Use a
    # signed matrix under reflection, taking traces of its even powers.
    import sympy as sp

    def mixed(left, right):
        n = len(left)
        def chain(v):
            return sp.Matrix(n, n, lambda i, j: v[i] if i == j else int(abs(i-j) == 1))

        cross = sp.diag(1, *([0]*(n-2)), -1)
        h = (-chain(left)).row_join(cross).col_join(cross.row_join(chain(right)))
        return 49*sp.eye(2*n) - h*h

    def differences(x, y):
        blocks = [mixed(x, y), mixed(x, x), mixed(y, y)]
        return [2*(blocks[0]**j).trace()-(blocks[1]**j).trace()-(blocks[2]**j).trace()
                for j in range(1, 7)]

    x = [1, 2, 1, 3, 2, 1, 2, 3]
    y = [3, 3, 2, 1, 3, 1, 1, 1]
    z = x.copy()
    z[3] = 1  # the changed site has fine time 7, outside the strip at L=3
    a, b = differences(x, y), differences(z, y)
    assert a == differences(y, x) and differences(x, x) == [0]*6
    assert a[:3] == b[:3] and any(a[:3]) and a[3:] != b[3:]
    assert Q(1)-Q(19, 25*49) == Q(1206, 1225)
    assert 2*2*6//2 == 12 and 7*12//2 == 42
    assert 176 + 17*48 + 2*96 == 1184
    assert 3*48 == 144 and 2*12*4//2 == 48


if __name__ == "__main__":
    check_strip()
    for n in (2, 4, 6, 8, 10, 12, 14, 16):
        trace_difference(n, 2*n+1, Q(36, 49), Q(3, 49))
    for n in (2, 4, 8):
        energy(n)
    print("PASS odd winding, first nonconstant term, energy bounds and volume exponents")
