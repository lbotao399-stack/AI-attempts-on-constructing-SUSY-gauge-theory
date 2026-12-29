#!/usr/bin/env python3
"""Finite checks for hot_sites.md. Standard library only. No statement about the gauge measure."""
from fractions import Fraction as Q
from itertools import product
import math

B0, LOSS = Q(17, 8), Q(1, 128)          # price of one witness, bound for 2 eps (M+1)


def partitions(n, top=None):
    top = n if top is None else top
    if n == 0:
        yield ()
        return
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def cycles(arrow):
    """Cycles of a partial map given as {vertex: target}."""
    found = set()
    for start in arrow:
        path, v = [], start
        while v in arrow and v not in path:
            path.append(v)
            v = arrow[v]
        if v in path:
            found.add(frozenset(path[path.index(v):]))
    return found


def exponent_checks():
    """All arrow graphs on one block: groups, at most one cold site, the mark's site, one free site."""
    graphs, least, old_worst = 0, None, None
    for hot in range(1, 5):
        for groups in partitions(hot):
            for cold, mark in product((0, 1), repeat=2):
                if hot + cold < 2:
                    continue
                kinds, big = [], []
                for g, size in enumerate(groups):
                    if size == 1:
                        kinds.append("hot")
                    else:
                        big.append(size)
                singles = kinds + ["cold"] * cold + ["mark"] * mark
                n = len(singles)
                targets = list(range(n)) + ["group"] * bool(big) + [None]   # None: arrow deleted
                for choice in product(targets, repeat=n):
                    if any(t == i for i, t in enumerate(choice)):
                        continue
                    arrow = {i: t for i, t in enumerate(choice) if isinstance(t, int)}
                    cyc = cycles(arrow)
                    if any(len(c) > 2 for c in cyc):
                        continue
                    graphs += 1
                    pairs = [c for c in cyc if all(singles[i] != "mark" for i in c)]
                    assert all(any(singles[i] == "hot" for i in c) for c in pairs)
                    assert len(pairs) <= kinds.count("hot")
                    e = B0 * len(groups) - 2 * len(pairs) + sum(k - 4 for k in big)
                    assert e >= (B0 - 2) * len(groups)
                    least = e if least is None else min(least, e)
    assert least - LOSS > Q(1, 16)
    return graphs, least


def tie_rule(side=4, points=4):
    """Nearest-neighbour arrows with ties to the smallest index have cycles of length two only."""
    tests = 0
    sites = list(product(range(side), repeat=2))
    def d(x, y):
        return max(1, sum(min(abs(a - b), side - abs(a - b)) ** 2 for a, b in zip(x, y)))
    for tup in product(sites, repeat=points - 1):
        pts = ((0, 0),) + tup
        full = {i: min((d(pts[i], pts[j]), j) for j in range(points) if j != i)[1] for i in range(points)}
        for drop in range(1 << points):               # members of larger groups carry no arrow
            part = {i: t for i, t in full.items() if not drop >> i & 1}
            assert all(len(c) == 2 for c in cycles(part))
            tests += 1
    return tests


def cluster_sum(n, radius, side):
    """a^{4n} * sum over n sites mutually within radius of the first, times a^{-3n}; a = 1/side."""
    ball = sum(1 for v in product(range(-radius, radius + 1), repeat=4) if sum(x * x for x in v) <= radius ** 2)
    a = Q(1, side)
    return a ** (4 * n) * side ** 4 * ball ** (n - 1) * a ** (-3 * n), ball


def cluster_checks():
    tests = 0
    for n in range(2, 8):
        for side in (16, 256, 4096):
            value, ball = cluster_sum(n, 2, side)
            assert value == ball ** (n - 1) * Q(1, side) ** (n - 4)
            tests += 1
    return tests


def grouping_checks(link=3, points=4, length=14):
    """Components at a linking distance: small diameter, and separated witnesses."""
    tests = 0
    for tup in product(range(length), repeat=points):
        comp = list(range(points))
        for i in range(points):
            for j in range(points):
                if abs(tup[i] - tup[j]) <= link:
                    old, new = comp[j], comp[i]
                    comp = [new if c == old else c for c in comp]
        for i in range(points):
            for j in range(points):
                gap = abs(tup[i] - tup[j])
                assert gap <= link * (points - 1) if comp[i] == comp[j] else gap > link
        tests += 1
    return tests


def price_checks():
    # witness (15/16) * 3 * (62/81) > 17/8, and the alternative threshold with pi <= 22/7
    assert Q(15, 16) * 3 * Q(62, 81) == Q(155, 72) > B0
    assert Q(99, 100) * 3 * Q(168, 25) / Q(22, 7) ** 2 > 2 + Q(1, 64)
    # broad condition: squared loss on a union of M+1 balls after removing the leading lines
    for m in range(2, 60):
        assert 1 - Q(2 * (m + 1), 64 * m * m) > Q(1, 4)
        assert Q(m * (m - 1), 64 * m * m) <= Q(1, 64)
    return 60


if __name__ == "__main__":
    g, least = exponent_checks()
    print("arrow graphs", g, "least exponent before the epsilon loss", least)
    print("tie rule", tie_rule(), "cluster sums", cluster_checks(),
          "groupings", grouping_checks(), "prices", price_checks())
