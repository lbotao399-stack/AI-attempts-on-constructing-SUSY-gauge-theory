"""Exact checks on signed paths, matrix resolution and the reflected contact.

Li Botao, operator. OpenAI Codex GPT-6 /root. These are finite algebra
checks. No ensemble estimate or analytic limit follows from them.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

rng = Random(2026122305)
checks = Counter()


def check(topic, ok):
    if not ok:
        raise AssertionError((topic, checks[topic]))
    checks[topic] += 1


def inverse(word):
    return tuple(-x for x in reversed(word))


def reduce_word(word):
    out = []
    for x in word:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def segment(i, j, step):
    x = i // step
    y = j // step
    a = (500 + i, 700 + i) if i % step else ()
    b = (500 + j, 700 + j) if j % step else ()
    mid = tuple(120 + k for k in range(min(x, y), max(x, y)))
    return reduce_word(a + (mid if x <= y else inverse(mid)) + inverse(b))


for step in range(1, 9):
    for i, j, k in product(range(-7, 9), repeat=3):
        word = segment(i, j, step) + segment(j, k, step)
        check("line with backtracking", reduce_word(word) == segment(i, k, step))
        check("reversal", inverse(segment(i, j, step)) == segment(j, i, step))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def area(x, y):
    return dot(x, x) * dot(y, y) - dot(x, y) ** 2


for _ in range(5000):
    y, z, x = (tuple(rng.randrange(-9, 10) for _ in range(4)) for _ in range(3))
    p = tuple(F(i + j, 2) for i, j in zip(y, x))
    check(
        "midpoint tube",
        4 * area(sub(p, z), sub(x, z)) == area(sub(x, y), sub(z, y)),
    )


def path(start, end, steps):
    point = list(start)
    records = []
    for j in range(1, steps + 1):
        for axis in range(4):
            goal = ((steps - j) * start[axis] + j * end[axis] + steps // 2) // steps
            direction = 1 if goal >= point[axis] else -1
            while point[axis] != goal:
                old = tuple(point)
                point[axis] += direction
                records.append((axis, min(old, tuple(point)), direction, j))
    check("endpoint", tuple(point) == end)
    return records


for _ in range(450):
    start, end = (tuple(rng.randrange(-120, 121) for _ in range(4)) for _ in range(2))
    steps = rng.randrange(1, 6)
    data = path(start, end, steps)
    check("no recurrence", len({row[:2] for row in data}) == len(data))
    parts = {}
    for axis, base, sign, j in data:
        check("orientation", (end[axis] - start[axis]) * sign > 0)
        key = (axis, base[:axis] + base[axis + 1 :])
        parts.setdefault(key, []).append(base[axis])
    for values in parts.values():
        check("interval", max(values) - min(values) + 1 == len(values))
    for width in (1, 2, 3):
        if max(map(abs, sub(end, start))) > 10 * steps * width:
            tail = data[-width:]
            check("final step", all(row[-1] == steps for row in tail))
            check(
                "private length", 4 * max(Counter(r[0] for r in tail).values()) >= width
            )


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def scale(c, a):
    return tuple(tuple(c * x for x in row) for row in a)


def add(a, b):
    return tuple(tuple(x + y for x, y in zip(t, u)) for t, u in zip(a, b))


def trans(a):
    return tuple(zip(*a))


def mul(a, b):
    return tuple(tuple(dot(row, col) for col in trans(b)) for row in a)


def pf(a):
    if not a:
        return 1
    value = 0
    for j in range(1, len(a)):
        rest = [k for k in range(1, len(a)) if k != j]
        minor = tuple(tuple(a[k][col] for col in rest) for k in rest)
        value += (-1) ** (j - 1) * a[0][j] * pf(minor)
    return value


def cofactor(a):
    out = []
    for i in range(len(a)):
        row = []
        for j in range(len(a)):
            if i == j:
                row.append(0)
                continue
            rest = [k for k in range(len(a)) if k not in (i, j)]
            minor = tuple(tuple(a[k][col] for col in rest) for k in rest)
            row.append((-1) ** (i + j) * (1 if i < j else -1) * pf(minor))
        out.append(tuple(row))
    return tuple(out)


charge = ((0, 0, 0, 1), (0, 0, -1, 0), (0, 1, 0, 0), (-1, 0, 0, 0))
gamma = tuple(
    tuple((1 if i < 2 else -1) * x for x in row) for i, row in enumerate(eye(4))
)
spin = scale(-1, mul(charge, gamma))
cinv = trans(charge)
check("charge", mul(charge, cinv) == eye(4))
check("time involution", mul(spin, spin) == eye(4))
check("reflection sign", mul(mul(spin, cinv), trans(spin)) == scale(-1, cinv))
check("symmetric reflection", spin == trans(spin))

# General real charge-compatible matrices include nonnormal examples.
# Compute the cofactor directly, including at rank two.
nonnormal = 0
for trial in range(62):
    base = tuple(tuple(rng.randint(-1, 1) for _ in range(4)) for _ in range(4))
    skew = add(base, scale(-1, trans(base)))
    if trial == 0:
        skew = ((0, 2, 0, 0), (-2, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
    d = mul(cinv, skew)
    check("charge transpose", mul(trans(d), charge) == mul(charge, d))
    if mul(d, trans(d)) != mul(trans(d), d):
        nonnormal += 1
    vacuum, full = pf(skew), cofactor(skew)
    check("undivided pair", mul(skew, full) == scale(vacuum, eye(4)))
    if trial == 0:
        check("saturation", vacuum == 0 and full[2][3] != 0)
    cutoff = add(eye(4), scale(-F(1, 81), mul(trans(d), d)))
    power, partial = eye(4), scale(0, eye(4))
    for depth in range(12):
        part = scale(F(1, 81), mul(mul(power, trans(d)), cinv))
        check("skew shell", trans(part) == scale(-1, part))
        power = mul(cutoff, power)
        partial = add(partial, scale(vacuum, part))
        star = add(full, scale(-1, partial))
        check("exact residual", star == mul(power, full))
        if not vacuum:
            check("null sector", star == full)
        else:
            raw = scale(F(1, vacuum), full)
            low = scale(F(1, vacuum), star)
            high = scale(F(1, vacuum), partial)
            for z, w in ((0, 1), (1, 0), (-2, 3)):
                changed = add(scale(-z, raw), scale(z - w, high))
                direct = add(scale(-z, low), scale(-w, high))
                check("source sign", changed == direct)
                check("four slots", pf(changed) == pf(direct))
check("nonnormal exercised", nonnormal == 59)

for k in range(5):
    for _ in range(12):
        m = tuple(tuple(rng.randrange(-3, 4) for _ in range(k)) for _ in range(k))
        det = sum(
            (-1) ** sum(p[i] > p[j] for j in range(k) for i in range(j))
            * prod(m[i][p[i]] for i in range(k))
            for p in permutations(range(k))
        )
        kernel = tuple((0,) * k + row for row in m) + tuple(
            tuple(-x for x in row) + (0,) * k for row in trans(m)
        )
        check("mixed determinant", pf(kernel) == (-1) ** (k * (k - 1) // 2) * det)
        reversed_kernel = tuple(
            tuple(-x for x in reversed(row)) for row in reversed(kernel)
        )
        check("reversed contacts", pf(reversed_kernel) == pf(kernel))

values = [1, 0, 1 + 2j, -2j, -2, 0]
gram = [[x.conjugate() * y for y in values] for x in values]
for i, j, k, col in product(range(len(values)), repeat=4):
    check("rank one", gram[i][j] * gram[k][col] == gram[i][col] * gram[k][j])
check("vacuum", gram[0][0] == 1)
print(f"Wilson radial: {sum(checks.values())} exact checks")
print(dict(sorted(checks.items())))
