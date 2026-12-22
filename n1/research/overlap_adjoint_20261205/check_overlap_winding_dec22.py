"""Exact winding, two-field, angular and flat-band checks.

OpenAI Codex GPT-6 /root under Li Botao. No ensemble simulation.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

checks = 0
rng = Random(2212202605)


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


# Explicit path geometry on a periodic test grid.
n = 8
spatial = list(product(range(3), (-1, 1)))
start = (0, 0, 0, 0)


def move(x, axis, side):
    y = list(x)
    y[axis] = (y[axis] + side) % n
    return tuple(y)


def step(x, axis, side):
    y = move(x, axis, side)
    return y, (x if side == 1 else y, axis)


def path(site, choices):
    x = site
    bonds = []
    for t in range(n):
        turn = choices[t // 2] if t % 2 == 0 else 0
        if turn:
            axis, side = spatial[turn - 1]
            x, edge = step(x, axis, side)
            bonds.append(edge)
        x, edge = step(x, 3, 1)
        bonds.append(edge)
        if turn:
            x, edge = step(x, axis, -side)
            bonds.append(edge)
    return x, bonds


for choice in product(range(7), repeat=n // 2):
    end, bonds = path(start, choice)
    check(end == start)
    check(len(set(bonds)) == len(bonds) == n + 2 * sum(j > 0 for j in choice))
    check(sum(mu == 3 for _, mu in bonds) == n)

centers = [start, (3, 3, 0, 0)]
alternates = [
    move(move(x, 3, t), axis, side)
    for x in centers
    for t in range(0, n, 2)
    for axis, side in spatial
]
check(len(alternates) == len(set(alternates)))
for x, y in combinations(alternates, 2):
    # A temporal plaquette uses temporal links at spatial distance one.
    check(all(move(x, axis, side) != y for axis, side in spatial))


# Unit quaternions rationally parametrized from Z^3. The scalar part
# times two is the fundamental character.
def random_q():
    z = [rng.randint(-3, 3) for _ in range(3)]
    r = sum(x * x for x in z)
    v = tuple(F(x, 1 + r) for x in [1 - r, *(2 * a for a in z)])
    check(sum(x * x for x in v) == 1)
    return v


def mul(u, v):
    a, b, c, d = u
    w, x, y, z = v
    return (
        a * w - b * x - c * y - d * z,
        a * x + b * w + c * z - d * y,
        a * y - b * z + c * w + d * x,
        a * z + b * y - c * x + d * w,
    )


def outer(x, y):
    return [[a * b for b in y] for a in x]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def norm2(x):
    return dot(x, x)


def mixture(columns, probabilities):
    return tuple(dot(probabilities, a) for a in zip(*columns))


unit = (F(1), F(0), F(0), F(0))
basis = [tuple(F(i == j) for j in range(4)) for i in range(4)]
p = F(2, 5)
law = (1 - p,) + (p / 6,) * 6
check(sum(law) == 1)
for trial in range(6):
    left = [[random_q() for j in range(7)] for _ in range(3)]
    right = [[random_q() for j in range(7)] for _ in range(3)]
    for family in (left, right):
        for row in family:
            mean = mixture(row, law)
            var = sum(
                law[i] * law[j] * (2 - 2 * dot(row[i], row[j]))
                for i, j in combinations(range(7), 2)
            )
            check(1 - norm2(mean) == var)
            check(
                var
                >= sum(
                    law[0] * law[j] * (2 - 2 * dot(row[0], row[j])) for j in range(1, 7)
                )
            )
    # Two copies use the SAME choices. Independently averaging the
    # two products gives a different test.
    table = outer(unit, unit)
    for x, y in zip(left, right):
        table = [
            [
                sum(
                    law[j]
                    * sum(
                        table[a][b] * mul(basis[a], x[j])[i] * mul(basis[b], y[j])[k]
                        for a, b in product(range(4), repeat=2)
                    )
                    for j in range(7)
                )
                for k in range(4)
            ]
            for i in range(4)
        ]
    brute = F(0)
    mean1 = mean2 = F(0)
    for choices in product(range(7), repeat=3):
        weight = prod(law[j] for j in choices)
        a = b = unit
        for t, j in enumerate(choices):
            a, b = mul(a, left[t][j]), mul(b, right[t][j])
        brute += weight * 4 * a[0] * b[0]
        mean1 += weight * 2 * a[0]
        mean2 += weight * 2 * b[0]
    check(brute == 4 * table[0][0])
    check(brute != mean1 * mean2)

for k in range(1, 70):
    check(3 * sum(j * j for j in range(-k, k + 1, 2)) == (k + 1) * k * (k + 2))
    for a in (F(1), F(3, 5), F(0), F(-5, 13), F(-1)):
        # cos(k phi) and SU(2) characters by distinct recurrences.
        c0, c1 = F(1), a
        prev, cur = F(0), F(1)
        for j in range(k):
            nxt = 2 * a * cur - prev
            check(2 * c1 == nxt - prev)
            prev, cur = cur, nxt
            c0, c1 = c1, 2 * a * c1 - c0


# Unit-radius complex branches represented by rational pairs.
def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cpower(x, k):
    z = (F(1), F(0))
    for _ in range(k):
        z = cmul(z, x)
    return z


# A b-term logarithmic derivative identity as a rational function.
# Product (1 - z omega^j) = 1-z^b. Averaging the finite cyclic
# spatial sums can also be checked coefficient by coefficient.
for width in (3, 9, 27, 81):
    for z in ((F(3, 5), F(4, 5)), (F(-5, 13), F(12, 13))):
        a, b = cpower(z, width)
        check(a * a + b * b == 1)
        s_b = F(width + 1, 2 * width)
        sin2, cos2 = (1 - a) / 2, (1 + a) / 2
        check(
            1 / (1 + cos2 / (s_b * s_b * sin2))
            == s_b * s_b * sin2 / (cos2 + s_b * s_b * sin2)
        )
    for alias in range(width):
        counts = [0] * width
        for step_index in range(width):
            counts[(step_index * alias) % width] += 1
        check(sum(counts) == width)
        if alias:
            # Invariance of the sum under a nontrivial cyclic phase.
            check(all(counts[j] == counts[(j - alias) % width] for j in range(width)))

lo, hi = F(333, 106), F(355, 113)
check(1 - (2 * hi / 96) ** 2 / 6 > F(99, 100))
check(1 - (hi / 64) ** 2 / 2 > F(99, 100))
check(F(100, 99) < 2 * F(99, 100))
check(F(99, 12800) > F(1, 130))
check(lo**2 / (648 * 130**2) > F(1, 1300000) > F(1, 750 * 23104))
d = F(1, 684)
first_moment = lo / 6 + F(1732, 1000) / 6 - 1 / lo
check(F(1732, 1000) ** 2 < 3)
check(first_moment == F(2179357, 4412250))
check(3 * (first_moment / 130 - d / 3) ** 2 > F(1, 31000))
check(
    (lo**2 / 3 - 2) / 130**2
    - 2 * d * (hi / 2 - 2 / hi) / 130
    + d * d
    - 260 * d**3 / (3 * lo)
    > F(1, 17500)
)
print(f"PASS {checks} exact winding, quaternion, character and gap checks")
