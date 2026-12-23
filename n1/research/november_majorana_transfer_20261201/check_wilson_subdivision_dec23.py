"""Finite checks for the Wilson subdivision and mass-insertion estimates.

OpenAI Codex GPT-6 /root under Li Botao. These check discrete geometry,
ordered coefficients and constants. No gauge-law or asymptotic estimate
is inferred from the tests.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random

checks = Counter()
rng = Random(202612230641)


def verify(group, good):
    if not good:
        raise AssertionError((group, checks[group]))
    checks[group] += 1


# Write every scale as an epsilon power. Verify the extreme lengths as
# well as the intervening dyadic exponents in the entire stated range.
g, rho, gap = 6, -2, 13
for j in range(201):
    length = -F(2, 3) - F(j, 600)
    verify("core", g + 3 * length >= 3 and g + 4 * length >= 2)
    verify("density", g - F(17, 8) + 3 * length >= F(7, 8))
    verify("density", g + 5 * length >= 1)
    verify("rough", g + 4 * length >= 2)
    verify("count", 3 - F(2, 3) * length <= F(11, 3))
    verify("smooth", 3 + length >= 2)
    verify("nonlinear", g + F(5, 2) * length > 0)
bottom = -F(2, 3)
failure = 2 - F(11, 3) * bottom
verify("failure", failure == F(40, 9) < g - 1 < 2 * g - 2)
verify("bottom", g + 6 * bottom == 2)
verify("union", failure - 4 * g == -F(176, 9) < -2 * g)
verify("resolvent", rho + 4 * g - gap == 9 and 3 * g - gap == 5)
verify("dense", -4 - 2 + 4 * g == 18)
verify("window", F(gap, g) == F(13, 6) > 2 + F(4, 29))
for j in range(14):
    for k in range(49):
        q = F(k, 48)
        d = F(1, 3 + j)
        b = j * d
        dt = d + (1 - q) * b
        verify("tilt", b + d - q * (b + d / 2) == dt - q * d / 2 >= dt / 2)
        verify("annulus", b + d - (b + d / 4) == 3 * d / 4)


# Enumerate every selection on a four-dimensional parent whose sixteen
# children may independently be retained or uncovered. Square the loss
# before taking the counting pairing. Include the two extreme selections.
for mask in range(1 << 16):
    n = mask.bit_count()
    # Child side two. A retained site has weight 1/2, an omitted site 1.
    u = [2 if mask >> i & 1 else 1 for i in range(16)]
    v = [1 + ((mask * (2 * i + 1) >> i) % 7) for i in range(16)]
    total = sum(x * x for x in u)
    verify("deficit", total == 16 + 3 * n)
    verify(
        "pairing",
        sum(x * y**2 for x, y in zip(u, v, strict=True)) ** 2
        <= total * sum(y**4 for y in v),
    )

# Aligned grid with different starting offsets and a partially untiled end.
for side in (2, 4, 8, 16):
    for size in range(2 * side, 4 * side + 1):
        grid = [set(range(i, i + side)) for i in range(1, size - side, side)]
        for point in range(size):
            start = min(max(point - side // 2, 0), size - side)
            cube = set(range(start, start + side))
            hits = [x for x in grid if x & cube]
            verify("deletion", point in cube and len(hits) <= 2)
            verify("deletion", (len(hits) * side) ** 4 <= 16 * side**4)


# Recursively subdivide a genuine four-dimensional box. Reconstruct the
# deficit by a different count grouped by the first failed parent.
def partition(top, bottom):
    children = tuple(product((0, 1), repeat=4))
    reached = [((0, 0, 0, 0), top)]
    weights = {}
    fails = Counter()
    while reached:
        origin, side = reached.pop()
        failed = rng.randrange(5) < 2
        if failed:
            fails[side] += 1
            if side > bottom:
                half = side // 2
                for offsets in children:
                    corner = tuple(
                        x + half * i for x, i in zip(origin, offsets, strict=True)
                    )
                    reached.append((corner, half))
                continue
        for x in product(*(range(i, i + side) for i in origin)):
            if x in weights:
                raise AssertionError("overlap")
            weights[x] = top if failed else top // side
    observed = sum(x**2 for x in weights.values())
    bound = top**4 + sum(
        n * side**4 * ((top // (side // 2)) ** 2 if side > bottom else top**2)
        for side, n in fails.items()
    )
    verify("tree", len(weights) == top**4 and observed <= bound)
    expected = top**4
    for side, n in fails.items():
        old = (top // side) ** 2
        new = top**2 if side == bottom else 4 * old
        expected += n * side**4 * (new - old)
    verify("tree", observed == expected)


for _ in range(30):
    partition(8, 2)


# Supports on a circle, embedded isometrically along one coordinate of
# the Euclidean four-torus. The minimum among two non-singleton supports
# need not itself be a metric. Only the added rows have point support.
N = 11
supports = ((0,), (9,), (1, 7), (3, 5), (2, 4, 8), (0, 10))
points = tuple((x,) for x in range(N))


def distance(a, b):
    return min(min((i - j) % N, (j - i) % N) for i in a for j in b)


@cache
def cost(rows):
    if not rows:
        return 0
    return min(
        distance(rows[0], rows[j]) + cost(rows[1:j] + rows[j + 1 :])
        for j in range(1, len(rows))
    )


for size in (0, 2, 4):
    for rows in combinations_with_replacement(supports, size):
        before = cost(rows)
        for x, y in combinations_with_replacement(points, 2):
            extra = (x, y, x, y)
            verify("matching", cost(rows + extra) == before)
verify("nonpoint", cost(((0,), (5,), (0, 5), (0, 5))) == 0 < cost(((0,), (5,))))
cost.cache_clear()


# Independent signed Berezin evaluation. Compare the skew Pfaffian
# recursion on the remaining slots to a product in the exterior algebra.
def wedge(left, right):
    out = Counter()
    for i, x in left.items():
        for j, y in right.items():
            if i & j:
                continue
            inversions = sum(
                (j & ((1 << k) - 1)).bit_count()
                for k in range(i.bit_length())
                if i >> k & 1
            )
            out[i | j] += (-1) ** inversions * x * y
    return out


def ordered(matrix, rows):
    n = len(matrix)

    @cache
    def pf(indices):
        if not indices:
            return 1
        i = indices[0]
        return sum(
            (-1) ** (k + 1) * matrix[i][j] * pf(indices[1:k] + indices[k + 1 :])
            for k, j in enumerate(indices)
            if k
        )

    total = 0
    for mask, coeff in rows.items():
        remaining = tuple(i for i in range(n) if not mask >> i & 1)
        power = sum((mask >> (i + 1)).bit_count() for i in remaining)
        total += (-1) ** power * coeff * pf(remaining)
    return total


for n in (4, 8):
    pairs = list(zip(range(0, n, 2), range(1, n, 2), strict=True))
    for mode in ("zero", "singular", "general"):
        mat = [[0] * n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            if mode == "general" or (mode == "singular" and j < n - 2):
                mat[i][j] = rng.randrange(-4, 5)
                mat[j][i] = -mat[i][j]
        exp0 = {0: 1}
        for i, j in combinations(range(n), 2):
            if mat[i][j]:
                exp0 = wedge(exp0, {0: 1, (1 << i) | (1 << j): mat[i][j]})
        if mode != "general":
            verify("zero", ordered(mat, {0: 1}) == 0)
        for h in range(0, n + 1, 2):
            for _ in range(4):
                rows = {0: 1}
                for _ in range(h):
                    rows = wedge(rows, {1 << i: rng.randrange(-2, 3) for i in range(n)})
                verify("rows", ordered(mat, rows) == wedge(rows, exp0)[(1 << n) - 1])
                for z0, z1 in product((-2, 0, 1), repeat=2):
                    shifts = [
                        (-1) ** (i + 1) * (z0 if i < 2 else z1)
                        for i in range(len(pairs))
                    ]
                    changed = [row[:] for row in mat]
                    by_order = Counter()
                    for (i, j), value in zip(pairs, shifts, strict=True):
                        changed[i][j] += value
                        changed[j][i] -= value
                    for k in range(len(pairs) + 1):
                        for selected in combinations(range(len(pairs)), k):
                            added = sum(3 << (2 * i) for i in selected)
                            by_order[k] += (
                                prod(shifts[i] for i in selected)
                                * wedge(wedge(rows, {added: 1}), exp0)[(1 << n) - 1]
                            )
                    verify("shift", ordered(changed, rows) == sum(by_order.values()))
                    verify("constant", by_order[0] == ordered(mat, rows))
                    if mode == "zero" and h == 0 and z0 * z1:
                        verify(
                            "saturation", sum(by_order.values()) == prod(shifts) != 0
                        )

# Two different signed histories can cancel after integration. Preserve
# both normalization derivatives and independent products.
for _ in range(240):
    p, q, r, s = (rng.randrange(-8, 9) for _ in range(4))
    x, y = (rng.randrange(1, 9) for _ in range(2))
    z = x + y
    a = (p, q)
    b = (r, s)
    first = sum(a[i] * b[j] for i, j in product(range(2), repeat=2))
    verify("histories", first == (p + q) * (r + s))
    t, u, v = (rng.randrange(-8, 9) for _ in range(3))
    derivative = F(t * (r + s) + (p + q) * u, z**2) - F(2 * first * v, z**3)
    verify(
        "quotient",
        derivative
        == F(t * z - (p + q) * v, z**2) * F(r + s, z)
        + F((p + q), z) * F(u * z - (r + s) * v, z**2),
    )

print("PASS", sum(checks.values()), "in", len(checks), "groups")
print(dict(sorted(checks.items())))
