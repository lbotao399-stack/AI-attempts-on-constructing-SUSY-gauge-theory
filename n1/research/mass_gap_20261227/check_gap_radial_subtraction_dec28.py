#!/usr/bin/env python3
"""Exact finite tests for gap_radial_subtraction_dec28.md (#305).

OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
Use python3 -I -B -W error. No operator or limit theorem is tested.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial


counts = Counter()


def check(group, value):
    if not value:
        raise AssertionError(group)
    counts[group] += 1


def spin():
    # Twice the two spins. The spherical diagonal invariant requires l=r.
    for l, r in product(range(16), repeat=2):
        pieces = range(abs(l-r), l+r+1, 2)
        check("diagonal", (0 in pieces) == (l == r))
        if l % 2 == 0:
            check("vector", all(j % 2 == 1 for j in range(abs(l-1), l+2, 2)))
        if (l+r) % 2 == 0:
            continue
        if l % 2 == 0:
            check("low", (l+r < 3) == ((l, r) == (0, 1)))
        # Squared extreme projection from Separation section 2.
        weights = [F((k+1)*factorial(l)*factorial(r),
                     factorial((l+r-k)//2)*factorial((l+r+k)//2+1))
                   for k in pieces]
        check("extremes", min(weights) > 0 and sum(weights) == 1)
        if l+r >= 3:
            # Shell estimate E^(j+1), one derivative and one curl factor.
            check("rescaled", (l+r+2+4)-9 == l+r-3 >= 0)
    for s, m, order in [(12, 0, 12), (13, 0, 13), (12, 1, 10), (14, 1, 12)]:
        check("orders", order+2-s+2*m == 2)


def determinant(a, b):
    return a[0]*b[1]-a[1]*b[0]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def solve():
    # d has one column u, e one row v orthogonal to u. Verify d* D^-1
    # on ker e in a non-diagonal basis, also when d has redundant inputs.
    for i, j, n in product(range(-5, 6), range(-4, 5), (1, 2, 7)):
        if i == j == 0:
            continue
        u = (i, j)
        v = (-n*j, n*i)
        for t in (0, 3):
            d = (u, (t*i, t*j))
            a = (1+t*t)*i*i+v[0]**2
            b = (1+t*t)*i*j+v[0]*v[1]
            c = (1+t*t)*j*j+v[1]**2
            det = a*c-b*b
            check("laplacian", det > 0 and all(dot(v, z) == 0 for z in d))

            def project(x, y):
                w = (F(c*x-b*y, det), F(a*y-b*x, det))
                return tuple(sum(z[k]*dot(z, w) for z in d) for k in range(2))

            check("right inverse", project(*u) == u)
            check("orthogonal", project(*v) == (0, 0))
        # Replacing e by zero adds middle cohomology.
        check("missing range", (i*i)*(j*j)-(i*j)**2 == 0)


def wedge(s, a):
    # Left multiplication by a linear combination of two exterior letters.
    return (0, s[0]*a[0], s[1]*a[0], determinant(s, a[1:3]))


def add(*args):
    return tuple(map(sum, zip(*args)))


def scale(c, x):
    return tuple(c*t for t in x)


def difference(a, b):
    return add(a, scale(-1, b))


def radial():
    zero = (0, 0, 0, 0)
    a, d = (2, 0, 0, -3), (3, 0, 0, 7)
    powers = (-8, -3, 0, 1, 4)
    for i, j in product(range(-3, 4), repeat=2):
        # Ordered basis (q,q') has determinant one. The q q' test is
        # frame independent even when q' alone depends on both columns.
        s, t = (1+i*j, i), (j, 1)

        def q(x):
            return wedge(s, x)

        def prime(x):
            return wedge(t, x)

        check("frame", q(prime(a)) == (0, 0, 0, a[0]))
        check("anticommute", add(prime(q(d)), q(prime(d))) == zero)
        check("square", q(q(a)) == prime(prime(a)) == zero)
        check("reversal", prime(q(a)) != q(prime(a)))
        for m in (2, -5):
            # Derivative acts by scalar m. s0=sqrt(r). Positive powers
            # model the integrable remainders at zero.
            def v(p):
                return prime((1+p*p, 0, 0, p))

            def z(p):
                return (2+p, 0, 0, 1-p)

            def du(p):
                return add(scale(m, v(p)), q(z(p)))

            def tail(f, s0):
                return add(*(scale(F(2, p)*s0**p, f(p)) for p in powers if p > 0))

            phi = q(prime(a))
            u = add(scale(m, prime(a)), q(d))
            h = difference(phi, q(tail(v, 1)))
            g = difference(u, tail(du, 1))
            y = difference(prime(a), tail(v, 1))
            primitive = difference(d, tail(z, 1))
            check("closed", q(h) == prime(h) == zero and q(g) == scale(m, h))
            check("local", q(y) == h and g == add(scale(m, y), q(primitive)))
            check("unit", u == add(scale(m, add(y, tail(v, 1))),
                                    q(add(primitive, tail(z, 1)))))
            check("dropping tail", h != phi and g != u)
            for depth in (1, 4, 13):
                s0 = F(1, 2**depth)
                # log(1/r) is formal. Test three independent substitutions.
                for log in (-2, 0, 9):
                    def integral(f, local):
                        return add(*(scale(log if p == 0 else F(2, p)*(1-s0**p), f(p))
                                     for p in powers if not local or p <= 0))

                    phib = difference(phi, q(integral(v, False)))
                    ub = difference(u, integral(du, False))
                    phic = difference(phib, q(tail(v, s0)))
                    uc = difference(ub, tail(du, s0))
                    check("H subtraction", add(phic, q(integral(v, True))) == h)
                    check("G subtraction", add(uc, integral(du, True)) == g)
                    check("contact", q(ub) == scale(m, phib))
                    check("ray", phib == q(add(difference(y, integral(v, True)),
                                              tail(v, s0))))
                    check("tail", abs(q(tail(v, s0))[3]) <= 13*s0)


if __name__ == "__main__":
    spin()
    solve()
    radial()
    print(dict(counts))
    print(sum(counts.values()), "finite checks in", len(counts), "groups")
