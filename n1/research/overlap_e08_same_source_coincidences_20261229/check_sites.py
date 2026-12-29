"""Exact finite checks of Count and of the short and long site prices."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def check(value):
    if not value:
        raise ValueError("site test failed")


def prices():
    total = wrong = 0
    for m in range(1, 129):
        for d in range(m + 1):
            theta = F(d, m)
            count = 2 + 2 * theta
            ordinary = count - F(5, 2) - F(17, 5) * theta
            short = count - F(3, 2) - F(5, 2)
            long = count - F(3, 2) - F(17, 5) * theta
            scalar = count - 4 - F(14, 5) * theta
            check(ordinary <= F(-1, 2) and scalar <= -2)
            check((min(short, long) == F(-9, 17)) == (34 * d == 25 * m))
            check(min(short, long) <= F(-9, 17))
            wrong += max(short, long) > F(-9, 17)
            for n in range(2, 9):
                check(4 + 4 * (n - 1) * theta <= n * count)
            total += 1
    check(wrong > 0)
    return total, wrong


def bounds(M, diam, graph, radius):
    """Reconstruct a free vertex on each cycle and edges into known points."""
    n = len(graph)
    starts = 0
    paid = []
    seen = set(range(n, n + 2))
    for root in range(n):
        if root in seen:
            continue
        path = []
        i = root
        while i not in seen and i not in path:
            path.append(i)
            i = graph[i]
        if i not in seen:
            cyc = path[path.index(i):]
            check(len(cyc) >= 2)
            check(len({radius[k] for k in cyc}) == 1)
            starts += 1
            seen.add(i)
        paid.extend(k for k in reversed(path) if k not in seen)
        seen.update(path)
    check(len(paid) + starts == n)
    # An integer ball of radius strictly less than 2R.
    bound = M ** (diam * starts)
    for i in paid:
        bound *= min(M, 4 * radius[i] - 1) ** diam
    check(bound <= 4 ** (diam * n) *
          prod((M * r) ** (diam // 2) for r in radius))
    return bound, starts


def torus(M, dim, n):
    # Include collisions, two distinct centers and exact distance ties.
    points = list(product(range(M), repeat=dim))
    dist = [[max(min(abs(x - y), M - abs(x - y)) for x, y in zip(a, b))
             for b in points] for a in points]
    counts = Counter()
    collisions = tied = cycles = 0
    for vs in product(range(len(points)), repeat=n):
        xs = vs + (0, len(points) - 1)
        graph, rs = [], []
        for i in range(n):
            costs = [(dist[xs[i]][x], j) for j, x in enumerate(xs) if j != i]
            # Reverse tie order on one parity of the labels.
            least = min(d for d, _ in costs)
            js = [j for d, j in costs if d == least]
            tied += len(js) > 1
            graph.append(js[i % 2] if len(js) > 1 else js[0])
            rs.append(1 << (max(1, least).bit_length() - 1))
        collisions += len(set(vs)) < n
        counts[tuple(graph), tuple(rs)] += 1
    for (g, r), size in counts.items():
        bound, c = bounds(M, dim, g, r)
        check(size <= bound)
        cycles += c * size
    check(sum(counts.values()) == M ** (n * dim))
    check(min(collisions, tied, cycles) > 0)
    return sum(counts.values()), len(counts), collisions, tied, cycles


def tied_cycles():
    total = 0
    for n in range(2, 8):
        g = tuple(range(1, n)) + (0,)
        for r in (1, 2, 4, 8, 16):
            m = 2 * r
            b, c = bounds(m, 4, g, (r,) * n)
            check(c == 1 and b == m ** (4 * n))
            total += 1
    return total


if __name__ == "__main__":
    a = torus(2, 4, 4)
    b = torus(5, 2, 3)
    c = torus(7, 2, 3)
    d = torus(4, 4, 2)
    print("PASS", "assignments, classes, collisions, ties, cycles",
          *[sum(v) for v in zip(a, b, c, d)], "tied cycles", tied_cycles(),
          "price exponents, exponents where the weaker choice fails", *prices())
