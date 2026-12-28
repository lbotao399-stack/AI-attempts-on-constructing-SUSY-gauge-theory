#!/usr/bin/env python3
"""Finite controls for gap_compact_family_dec28.md (#305).

Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Run python3 -I -B -W error. These rational examples do not test the
physical limits, sector hypotheses or an infinite-dimensional gap.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product


counts = Counter()


def check(group, ok):
    if not ok:
        raise AssertionError(group)
    counts[group] += 1


def mm(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in zip(*b, strict=True)) for row in a)


def spin():
    # Average on the two-element group. Transport from the reference
    # involution H to a conjugate A in nonorthogonal coordinates.
    identity = ((1, 0), (0, 1))
    h = ((1, 0), (0, -1))
    for k in range(-8, 9):
        t = F(k, 8)
        a = ((1, -2*t), (0, -1))
        check("involution", mm(a, a) == identity)
        m = mm(a, h)
        s = tuple(tuple(F(m[i][j] + identity[i][j], 2) for j in range(2)) for i in range(2))
        check("intertwining", mm(a, s) == mm(s, h))
        check("inverse", mm(s, ((1, -t), (0, 1))) == identity)
        if t:
            check("wrong Haar order", mm(a, mm(h, a)) != mm(mm(h, a), h))
        for n in range(1, 15):
            z = F(2**n)
            # Continue the generator, keeping both boost signs.
            for b in (z, 1/z):
                boost = ((b, t*(1/b - b)), (0, 1/b))
                check("continued action", mm(boost, s) == mm(s, ((b, 0), (0, 1/b))))
                check("weight growth", max(abs(x) for row in boost for x in row) <= z)


def primitives():
    # A=C=Q, B=Q^2 with the 1-norm. The limiting pair is the inclusion
    # and projection of complementary axes. Nearby axes can tilt and
    # the first column can change size. R(x,y)=x and S(z)=(0,z).
    for j, k in product(range(-16, 17), repeat=2):
        p, t = F(j, 32), F(k, 32)
        w = 1-p
        d, e = ((w,), (t*w,)), ((-t, 1),)
        check("complex", mm(e, d) == ((0,),))
        error = abs(p) + abs(t*w) + abs(t)
        # In the Euclidean coordinates the exact eigenvalues of
        # d d* + e* e are w^2(1+t^2) and 1+t^2.
        lap = ((w*w+t*t, t*(w*w-1)), (t*(w*w-1), 1+t*t*w*w))
        for u, v, eigen in ((1, t, w*w*(1+t*t)), (-t, 1, 1+t*t)):
            check("Laplacian", mm(lap, ((u,), (v,))) == ((u*eigen,), (v*eigen,)))
        if error > F(1, 2):
            continue
        check("uniform inverse", w*w*(1+t*t) >= F(1, 4))
        for x in range(-4, 5):
            y = t*x
            check("residual", abs(x-w*x) + abs(y-t*w*x) <= error*(abs(x)+abs(y)))
            check("section", mm(d, ((x/w,),)) == ((x,), (y,)))
            check("twice", abs(x/w) <= 2*(abs(x)+abs(y)))
    # Failure controls. Exactness only before the limit is insufficient.
    for n in range(3, 36):
        check("missing limit", F(1, n)*n == 1 and n > 2)
        check("missing chain", mm(((F(1, n), 1),), ((1,), (0,))) != ((0,),))


def exponents():
    for k, w in product(range(1, 15), range(3, 11)):
        ell = 7*k + 6*(w+1)
        check("small heat", -k + F(ell-k, 6) == w+1)
        check("shortfall", -k + F(ell-1-k, 6) < w+1)
    for u, v, m in product(range(8), range(8), range(1, 19)):
        eps = F(1, 100)
        if m > 2*7:
            check("Neumann tail", m*(1-2*eps) > u-v)
    for j2 in range(3, 20, 2):
        check("high spin", F(j2, 2)+1+2-F(9, 2) == F(j2-3, 2) >= 0)
    check("missing derivative", F(3, 2)+1+1-F(9, 2) < 0)
    for n, l in product(range(36), range(2, 10)):
        target = 12*l + 24*n
        check("nonlinear power", F(target, 5)-F(6*target, 5)+target+24 == 24)
        check("remainder", -F(132*l+120*n, 5)+target+24 == 24-F(72*l, 5))


if __name__ == "__main__":
    spin()
    primitives()
    exponents()
    print(dict(counts))
    print(sum(counts.values()), "finite checks in", len(counts), "groups")
