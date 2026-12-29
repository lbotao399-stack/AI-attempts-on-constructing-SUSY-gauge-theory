#!/usr/bin/env python3
"""Finite checks for moment.md: the pointwise bound (2) in exact arithmetic, and its constants.

Unitary invariance lets us use the canonical frame as the coordinate frame.
All heights are rational points of the circle, so words are exact rationals.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, sqrt
import random

rng = random.Random(20261229)
count = {}


def ok(name, cond):
    assert cond, name
    count[name] = count.get(name, 0) + 1


def det(M):
    M = [r[:] for r in M]
    n, d = len(M), F(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i]), None)
        if p is None:
            return F(0)
        if p != i:
            M[i], M[p], d = M[p], M[i], -d
        d *= M[i][i]
        for r in range(i + 1, n):
            if M[r][i]:
                t = M[r][i] / M[i][i]
                M[r] = [x - t * y for x, y in zip(M[r], M[i])]
    return d


def pf(M):
    n = len(M)
    if n == 0:
        return F(1)
    out = F(0)
    for j in range(1, n):
        if M[0][j]:
            keep = [k for k in range(1, n) if k != j]
            out += (-1) ** (j - 1) * M[0][j] * pf([[M[p][q] for q in keep] for p in keep])
    return out


def word(rows, c, s):
    """Coefficient of prod(c_j + s_j pi_j) on ordered rows; polynomial, no inverse."""
    k, n = len(rows), len(c)
    out = F(0)
    for S in combinations(range(n), k // 2):
        w = F(1)
        for j in range(n):
            w *= s[j] if j in S else c[j]
        if w:
            out += w * det([[r[x] for j in S for x in (2 * j, 2 * j + 1)] for r in rows])
    return out


def circle(t):
    return 2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)


def dfact(n):
    return 1 if n <= 0 else n * dfact(n - 2)


def const(k):
    return sqrt(8 / 3) * sum(comb(k, 2 * h) * dfact(k - 2 * h - 1) * sqrt(factorial(2 * h))
                             * (7 / 3) ** ((h + 1) / 2) for h in range(k // 2 + 1))


# (1): the product form agrees with p Pf(K C^-1) when every height is positive.
for _ in range(60):
    n, k = rng.randint(2, 4), rng.choice([2, 4])
    cs = [circle(F(rng.randint(1, 9), 10)) for _ in range(n)]
    c, s = [x[0] for x in cs], [x[1] for x in cs]
    rows = [[F(rng.randint(-3, 3)) for _ in range(2 * n)] for _ in range(k)]
    p = F(1)
    for x in c:
        p *= x
    A = [[sum(s[j] / c[j] * (u[2 * j] * v[2 * j + 1] - u[2 * j + 1] * v[2 * j]) for j in range(n))
          for v in rows] for u in rows]
    ok('product form', word(rows, c, s) == p * pf(A))

# (2): all independent heights, kernels, ties, sparse rows, heights far below and above m.
worst = {2: 0.0, 4: 0.0}
kernel = tied = 0
for trial in range(420):
    k = 2 if trial % 2 else 4
    n = rng.randint(max(2, k // 2), 5 if k == 2 else 4)
    m = F(1, rng.choice([2, 3, 7, 40, 1000]))
    pts = []
    while len(pts) < n:
        r, kind = rng.choice([1, 2, 2]), rng.random()
        if kind < .2:
            t = F(0)
        elif kind < .65:
            t = m / 2 * F(1, rng.choice([1, 2, 5, 30, 10 ** 4, 10 ** 9]))
        else:
            t = min(F(19, 20), m * rng.choice([1, 2, 3, 10, 50]))
        pts += [circle(t)] * r
    pts = pts[:n]
    c, s = [x[0] for x in pts], [x[1] for x in pts]
    kernel += 0 in c
    tied += len(set(c)) < n
    d2 = [x * x + m * m * (1 - x * x) for x in c]
    L = [x <= m for x in c]
    for j in range(n):
        ok('d >= m', d2[j] >= m * m)
        if L[j]:
            ok('low height', d2[j] >= c[j] ** 2 * (2 - m * m) and d2[j] <= 2 * m * m)
        else:
            ok('high height', d2[j] < 2 * c[j] ** 2 and s[j] <= c[j] / m)
    rows = [[F(rng.randint(-4, 4)) if rng.random() < .7 else F(0) for _ in range(2 * n)]
            for _ in range(k)]
    if rng.random() < .3:                       # repeated or aligned rows before projection
        rows[1] = rows[0][:]
    lab = sorted(set(c))
    total = F(0)
    for hs in product(lab, repeat=k):
        cut = [[x if c[i // 2] == h else F(0) for i, x in enumerate(r)] for r, h in zip(rows, hs)]
        total += abs(word(cut, c, s))
    ref2 = m * sum(x * x * s[i // 2] ** 2 / d2[i // 2] for i, x in enumerate(rows[0]))
    for r in rows[1:]:
        ref2 *= sum(x * x for x in r) / m
    for j in range(n):
        ref2 *= d2[j] if L[j] else c[j] ** 2
    if ref2 == 0:
        ok('zero reference', total == 0)
        continue
    bound = F(const(k)).limit_denominator(10 ** 9) * F(999, 1000)
    ok('pointwise bound', total ** 2 <= bound ** 2 * ref2)
    worst[k] = max(worst[k], sqrt(float(total ** 2 / ref2)))
assert kernel > 40 and tied > 100

# The low sum does not grow with the number n of low pairs.
for h in range(5):
    top = max(comb(n, h) * F(4, 7) ** (n - h) for n in range(h, 200))
    ok('count free', top <= F(7, 3) ** (h + 1))

# Negative control: without antisymmetry one pair and two Wick factors are unbounded as c -> 0.
for e in (3, 6, 9):
    c, s = circle(F(1, 10 ** e))
    r = [[F(1), F(0)], [F(0), F(1)], [F(1), F(0)], [F(0), F(1)]]
    ok('whole coefficient', word(r, [c], [s]) == 0 and c * (s / c) ** 2 > 10 ** (e - 1))

# Lower bound of section 3 for the two-height model: (c^2/(q r^2)) m^4/(4 c^4) = z^4 N^(3+delta) e^(2 sqrt N)/4.
for N in (4, 16, 64):
    a, z, E, dl = F(1, 97), F(1, 11), F(1, 3 ** int(sqrt(N))), F(1, int(sqrt(N)))   # E ~ e^-sqrt N, dl = N^-1/2
    q, m = a / N, a * z
    c, r2 = q * E, a * dl
    ok('two-height model', c ** 2 / (q * r2) * m ** 4 / (4 * c ** 4) == z ** 4 * N ** 3 / dl / E ** 2 / 4)

print('PASS', sum(count.values()), count)
print('largest ratio in (2):', {k: round(v, 3) for k, v in worst.items()},
      'against C_k =', {k: round(const(k), 2) for k in worst})
