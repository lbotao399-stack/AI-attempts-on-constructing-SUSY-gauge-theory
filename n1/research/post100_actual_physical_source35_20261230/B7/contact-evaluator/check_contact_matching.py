#!/usr/bin/env python3
"""Finite exact sign regression: original left-source inverse contact -> ordinary slot word.
Not an actual RG/field construction; formal distinct contact pair variables, all matchings.
"""
from itertools import combinations
from functools import lru_cache
from fractions import Fraction


def sign(l):
    return (-1) ** sum(a > b for i, a in enumerate(l) for b in l[i + 1:])


def s(k):
    return (-1) ** (k * (k - 1) // 2)


@lru_cache(None)
def rec(xs):
    """Ordinary evaluator: unmatched first or paired to j-th tail position."""
    if not xs:
        return {((), ()): 1}
    f, *tail = xs
    result = {}
    for (ps, rest), v in rec(tuple(tail)).items():
        result[(ps, (f,) + rest)] = v
    for j, g in enumerate(tail):
        for (ps, rest), v in rec(tuple(tail[:j] + tail[j + 1:])).items():
            key = (tuple(sorted(((f, g),) + ps)), rest)
            result[key] = (-1) ** j * v
    return result


def direct(k):
    """Expand inverse left exponential, then actual U01 slot-order conversion."""
    pairs = tuple(combinations(range(k), 2))
    out = {}
    for p in range(k // 2 + 1):
        for ps in combinations(pairs, p):
            selected = tuple(z for pair in ps for z in pair)
            if len(set(selected)) != 2*p:
                continue
            rest = tuple(i for i in range(k) if i not in selected)
            out[(ps, rest)] = s(k) * (-1) ** p * s(len(rest)) * sign(selected + rest)
    return out


total = 0
for k in range(10):
    a, b = rec(tuple(range(k))), direct(k)
    assert a == b, (k, a, b)
    total += len(a)
    for ps, r in a:
        assert s(k) * (-1)**len(ps) * s(len(r)) == 1
print(f"PASS: {total} exact signed matchings for k=0..9; original left-to-ordinary sign and positive J recursion agree")
