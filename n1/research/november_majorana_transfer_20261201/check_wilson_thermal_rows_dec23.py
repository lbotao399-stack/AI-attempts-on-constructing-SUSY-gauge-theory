"""Exact finite tests of the signed thermal-row estimates.

OpenAI Codex GPT-6 /root under Li Botao. No simulation of asymptotic
suppression, a full gauge integral, or critical Wilson tuning.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random

rng = Random(2026122302)
checks = Counter()


def check(topic, predicate):
    if not predicate:
        raise AssertionError((topic, checks[topic]))
    checks[topic] += 1


def mul(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def inverse(u):
    a, b, c, d = u
    check("unit determinant", a * d - b * c == 1)
    return (d, -b, -c, a)


identity = (1, 0, 0, 1)
shift = (F(1, 2), 0, 0, F(2))
rot = (F(3, 5), F(4, 5), F(-4, 5), F(3, 5))
turn = (0, -1, 1, 0)
check("noncommuting", mul(shift, rot) != mul(rot, shift))

# Start a planar piece strictly after an x step. Its substitution
# uses only its own prefix. The previous segment is left unchanged.
for length in range(1, 22):
    for _ in range(12):
        outside = rng.choice((rot, inverse(rot), turn))
        before = after = power = identity
        point = [1, 3, 0, 0]
        for i in range(length):
            point[2 + i % 2] += 1
            link = rng.choice((rot, inverse(rot), turn, identity))
            updated = mul(mul(mul(inverse(before), shift), before), link)
            before = mul(before, link)
            after = mul(after, updated)
            power = mul(power, shift)
            check("prefix product", after == mul(power, before))
            check("planar slice", point[:2] == [1, 3])
        check("cut product", mul(outside, after) == mul(mul(outside, power), before))
        check(
            "wrong prefix detected",
            mul(outside, after) != mul(power, mul(outside, before)),
        )

for beta in range(2, 65):
    for crossings in (0, 1, beta**3 - 1, beta**3, beta**6):
        rest = beta**6 - crossings
        check(
            "bent piece", crossings >= beta**3 or 3 * rest >= (1 + crossings) * beta**3
        )
for n in range(1, 9):
    for endpoints in product(range(7), repeat=2):
        # A monotone path intersects a straight axis in one interval.
        word = [0] * n + [1] * endpoints[0] + [2] * endpoints[1]
        rng.shuffle(word)
        pos = [0, 0, 0]
        intervals = {}
        for axis in word:
            key = (axis, tuple(pos[i] for i in range(3) if i != axis))
            intervals.setdefault(key, []).append(pos[axis])
            pos[axis] += 1
        for values in intervals.values():
            check("one interval", values == list(range(values[0], values[-1] + 1)))
for size in (81, 243, 729):
    for n in range(1, 60):
        endpoints = sorted([0, size] + [rng.randrange(size + 1) for _ in range(2 * n)])
        longest = max(y - x for x, y in zip(endpoints, endpoints[1:]))
        check("piece pigeonhole", (2 * n + 1) * longest >= size)
        beta = 9
        check("short piece", longest >= beta or 2 * n + 1 > beta)
for n in range(8):
    for label in range(30):
        possible = {label}
        for _ in range(n):
            possible |= {z for p in possible for z in range(abs(p - 2), p + 3, 2)}
        check("observed spin tail", min(possible) >= max(label - 2 * n, 0))


# The surplus graph is a functional graph. Costs here are powers of a
# before the harmless B factors. 0 denotes a fixed target, -1 a free end.
def exponent(dest):
    seen = set()
    value = F(0)
    for i in range(1, len(dest) + 1):
        chain = []
        while i > 0 and i not in seen and i not in chain:
            chain.append(i)
            i = dest[i - 1]
        if not chain:
            continue
        if i in chain:
            start = chain.index(i)
            length = len(chain) - start
            check("no self cycle", length >= 2)
            value += F(3 * start, 2)
            value += 1 if length == 2 else F(3 * length, 2) - 3
        elif i == -1:
            value += F(1, 2) + F(3, 2) * (len(chain) - 1)
        else:
            value += F(3, 2) * len(chain)
        seen.update(chain)
    return value


for p in range(1, 6):
    choices = [[j for j in range(-1, p + 1) if j != i] for i in range(1, p + 1)]
    for graph in product(*choices):
        check("placement power", exponent(graph) >= F(p, 2))

for k, p in product(range(21), repeat=2):
    n = 2 * k + p
    check(
        "label factorials",
        comb(k + p, k) * factorial(k) * factorial(p) == factorial(k + p),
    )
    check("graph factorial", (n + 2) ** p <= factorial(p) * 3 ** (n + 2))
    check("cycle exponents", p < 3 or 3 * p - 6 >= p)


def parity(indices):
    swaps = sum(x > y for i, x in enumerate(indices) for y in indices[i + 1 :])
    return (-1) ** swaps


def pf(matrix, indices):
    if len(indices) % 2:
        return 0
    if not indices:
        return 1
    return sum(
        (-1) ** (i + 1)
        * matrix[indices[0]][indices[i]]
        * pf(matrix, indices[1:i] + indices[i + 1 :])
        for i in range(1, len(indices))
    )


# Independent matching expansion versus the all-tag Pfaffian. For
# the negative exponent the source mixed entry is -G, the field one +G.
for k, count in product(range(5), range(7)):
    n = k + count
    matrix = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        if j >= k:
            matrix[i][j] = rng.randint(-3, 3)
            matrix[j][i] = -matrix[i][j]
    pairs = 0
    for slots in permutations(range(k, n), k):
        rest = tuple(i for i in range(k, n) if i not in slots)
        word = [r for j, v in enumerate(slots) for r in (j, v)] + list(rest)
        term = parity(word) * pf(matrix, rest)
        for j, v in enumerate(slots):
            term *= matrix[j][v]
        pairs += term
    check("signed matching", pairs == pf(matrix, tuple(range(n))))
    if k == count:
        det = 0
        for perm in permutations(range(k)):
            term = parity(perm)
            for j, v in enumerate(perm):
                term *= -matrix[j][k + v]
            det += term
        check(
            "field sign",
            pairs * (-1) ** (n * (n - 1) // 2) == (-1) ** (k * (k - 1) // 2) * det,
        )


# Compare mixed path words with interval arithmetic, using the literal
# t,x,y,z digit order and a common lift. Degenerate runs are omitted.
def runs(root, end, kind, short):
    delta = [y - x for x, y in zip(root, end)]
    t, x, y, z = delta
    if kind == 0:
        moves = [
            (i, d * (delta[i] // d % 3))
            for d in (729, 243, 81, 27, 9, 3, 1)
            for i in range(4)
        ]
    elif kind == 1:
        moves = [(1, x), (2, y), (3, z), (0, t)]
    else:
        moves = [
            (2, y),
            (3, z),
            (1, max(0, x - short)),
            (0, max(0, t - short)),
            (1, min(x, short)),
            (0, min(t, short)),
        ]
    pos = list(root)
    output = []
    for i, distance in moves:
        if not distance:
            continue
        output.append((i, tuple(pos), distance))
        pos[i] += distance
    check("endpoints", tuple(pos) == end)
    return output


def reduce_pair(p, q):
    p = list(p)
    q = list(q)
    while p and q and p[-1][0] == q[-1][0]:
        i, x, dx = p.pop()
        j, y, dy = q.pop()
        check(
            "common endpoint",
            all(x[r] + (i == r) * dx == y[r] + (j == r) * dy for r in range(4)),
        )
        if dx > dy:
            p.append((i, x, dx - dy))
        if dy > dx:
            q.append((i, y, dy - dx))
    return p, q


origin = (0,) * 4
for indices in product(range(3), repeat=4):
    root = tuple(243 * i for i in indices)
    end = tuple(u + h for u, h in zip(root, (123, 103, 118, 141)))
    for left, right in product(range(3), repeat=2):
        p = runs(origin, end, left, 30)
        q = runs(root, end, right, 30)
        first, second = reduce_pair(p, q)
        if left == right == 0:
            check("tree prefix", not second and first == runs(origin, root, 0, 30))
        elif left == right:
            order = (1, 2, 3, 0) if left == 1 else (2, 3, 1, 0)
            different = [i for i in order if root[i]]
            if not different or different[-1] == order[0]:
                check(
                    "fixed link", not second and first == runs(origin, root, left, 30)
                )
            else:
                axis = different[-1]
                check(
                    "moving link", first[-1][0] == axis and first[-1][2] == root[axis]
                )
                check(
                    "no repeated line",
                    all(i != axis for i, _, _ in first[:-1] + second),
                )
        else:
            t, x, y, z = end
            if 0 in (left, right):
                axis, start, length = 0, (t - 30, x, y, z), 15
            else:
                axis, start, length = 1, (t - 30, x - 30, y, z), 30
            for w in range(start[axis], start[axis] + length):
                uses = sum(
                    i == axis
                    and pos[axis] <= w < pos[axis] + dist
                    and all(pos[r] == start[r] for r in range(4) if r != axis)
                    for i, pos, dist in p + q
                )
                check("private line", uses == 1)
print("Wilson thermal rows:", sum(checks.values()), "exact checks")
print(dict(sorted(checks.items())))
