"""Exact finite tests of gluing, relative determinants and conditional exchange.

Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
The finite models here do not test volume uniformity.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

checks = Counter()


def check(topic, value):
    if not value:
        raise AssertionError((topic, checks[topic]))
    checks[topic] += 1


def fold(x, width):
    tile, offset = divmod(x, width)
    return width - 1 - offset if tile % 2 else offset


# Reflected identical bins with noncommuting labels. On a once-cut
# plaquette the two tangential letters must be *exact inverses* in the
# zero-diameter test, including the closure on the final tile.
def letter(x, axis, step, width, period):
    y = list(x)
    y[axis] = (y[axis] + step) % period
    start = tuple(fold(t, width) for t in x)
    stop = tuple(fold(t, width) for t in y)
    if start == stop:
        return tuple(y), None
    return tuple(y), (min(start, stop), axis, stop[axis] - start[axis])


for n, copies in ((2, 2), (3, 2), (2, 6)):
    side = n * copies
    for base in product(range(side), repeat=4):
        for i, j in combinations(range(4), 2):
            crossed = sum(base[k] % n == n - 1 for k in (i, j))
            if not crossed:
                continue
            pos = base
            word = []
            for axis, step in ((i, 1), (j, 1), (i, -1), (j, -1)):
                pos, token = letter(pos, axis, step, n, side)
                if token is not None:
                    word.append(token)
            check("closed", pos == base)
            if crossed == 2:
                check("double seam", not word)
            else:
                a, b = word
                check("single seam", a[:2] == b[:2] and a[2] == -b[2])
                check("orientation", abs(a[2]) == 1)


# Exact noncommuting, nonsingular matrices with positive determinant.
# Duplicate their action on a second identical copy. The Majorana
# square root of the determinant on the two copies is the original
# determinant. Compare the relative determinant and both references.
def det(a):
    x, y, z, w = a
    return x * w - y * z


def inv(a):
    x, y, z, w = a
    return tuple(F(t, det(a)) for t in (w, -y, -z, x))


def mul(a, b):
    x, y, z, w = a
    p, q, r, s = b
    return x * p + y * r, x * q + y * s, z * p + w * r, z * q + w * s


def ratio(a, b):
    delta = tuple(y - x for x, y in zip(a, b))
    x, y, z, w = mul(inv(a), delta)
    return det((1 + x, y, z, 1 + w))


fields = [(1, 2, 0, 1), (3, -1, 1, 1), (2, 1, -1, 4), (4, -2, 0, 4)]
collar = [F(3, 7), F(1, 3), F(1), F(0)]
weights = [u * det(a) for a, u in zip(fields, collar)]
law = [v / sum(weights) for v in weights]
for a, b, c in product(fields, repeat=3):
    check("finite relative weight", ratio(a, b) == F(det(b), det(a)))
    check("cocycle", ratio(a, b) * ratio(b, c) == ratio(a, c))
    check("nonzero slot", ratio(a, b) > 0)
for i, a in enumerate(fields):
    replacement = [u * ratio(a, b) for b, u in zip(fields, collar)]
    check("conditional reference", [x / sum(replacement) for x in replacement] == law)
    for j, b in enumerate(fields):
        # Square the nonnegative factors, avoiding numerical roots.
        lhs = (law[i] * collar[j]) ** 2 * ratio(a, b)
        rhs = (law[j] * collar[i]) ** 2 * ratio(b, a)
        check("swap", lhs == rhs)


# Truncation degree and distance in the distant slab estimate.
for d in range(400, 30300):
    h = isqrt(d) // 20
    check("local monomials", 4 * h * h < d)
    check("growth", 1600 * h * h >= d)
for m in (F(1, 4), F(1, 16), F(1, 32)):
    for j in range(1, 13):
        v = (1 - m * m) ** j
        check("inverse tail", sum((1 - m * m) ** k for k in range(j)) * m * m == 1 - v)
        check("fixed mass", 0 < v < 1)
for i in range(1, 8):
    for j in range(1, i + 1):
        n = 16 * 3**j
        v = (32 * 3**i) ** 4
        count = (2 * 3 ** (i - j)) ** 4
        check("surface cost", count * n**3 * n == v)
        check("even tiles", (32 * 3**i) % (2 * n) == 0)


print(f"overlap thermal boxes: {sum(checks.values())} exact checks")
print(dict(sorted(checks.items())))
