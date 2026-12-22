"""Finite geometry, conditional entropy and SU(2) arithmetic checks.

OpenAI Codex GPT-6 /root under Li Botao. These finite checks do not test
the imported uniform spectral estimates or sample a physical ensemble.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

checks = 0
rng = Random(2212202608)


def check(test):
    global checks
    if not test:
        raise AssertionError(checks)
    checks += 1


def arc(start, length, period):
    return {(start + x) % period for x in range(length)}


# Encode links by (spatial or temporal, time of start).
def interior(j, length, n):
    return {(0, t) for t in arc(j + 1, length - 2, n)} | {
        (1, t) for t in arc(j, length - 1, n)
    }


def half(start, n):
    return {(0, t) for t in arc(start, n // 2, n)} | {
        (1, t) for t in arc(start, n // 2 - 1, n)
    }


for n in (24, 32, 48, 64, 96):
    all_links = set(product(range(2), range(n)))
    faces = [{(1, t), (0, t), (0, (t + 1) % n)} for t in range(n)] + [
        {(0, t)} for t in range(n)
    ]
    for length in range(4, n // 3 + 1):
        number = n // (3 * length)
        starts = Counter()
        for h in range(n):
            blocks = [interior(h + length * i, length, n) for i in range(number)]
            union = set().union(*blocks)
            check(len(union) == number * (2 * length - 3))
            check(all(sum(bool(f & b) for b in blocks) <= 1 for f in faces))
            for i, current in enumerate(blocks):
                j = (h + length * i) % n
                starts[j] += 1
                a = (j + length) % n
                opposite = (a + n // 2) % n
                crossings = {(1, (s - 1) % n) for s in (a, opposite)}
                spatial = {(0, (s - t) % n) for s in (a, opposite) for t in (0, 1)}
                first, second = half(opposite, n), half(a, n)
                future = set().union(*blocks[i + 1 :])
                past = all_links - current - future
                check(current <= first and future <= second)
                check(crossings | spatial <= past)
                check(not (first & second))
                check(first | second | crossings == all_links)
                check(past - crossings == (first - current) | (second - future))
        check(starts == Counter({t: number for t in range(n)}))


# On an even three-torus, each temporal plaquette has one free bond.
for n in (4, 6, 8):
    sites = list(product(range(n), repeat=3))
    for parity in range(2):
        free = {x for x in sites if sum(x) % 2 == parity}
        check(2 * len(free) == len(sites))
        for x, axis in product(sites, range(3)):
            y = list(x)
            y[axis] = (y[axis] + 1) % n
            check((x in free) + (tuple(y) in free) == 1)
    for d in range(1, 9):
        pattern = rng.sample(sites, d)
        counts = Counter(
            tuple((v + w) % n for v, w in zip(x, y)) for x, y in product(sites, pattern)
        )
        check(counts == Counter({x: d for x in sites}))

for length in range(4, 513):
    for parity in range(2):
        slots = sum(t % 2 == parity for t in range(length - 1))
        check(2 * slots >= length - 2)
        check(8 * (slots - F(length, 8)) >= length)


# Exact conditional KL: use e^(mass times relative entropy) for integer
# tables. Multiplication encodes the chain rule without rounding any log.
def marginal(table, axes):
    counts = Counter()
    for row, mass in table.items():
        counts[tuple(row[i] for i in axes)] += mass
    return counts


def entropy(table, axes):
    counts = marginal(table, axes)
    total = sum(counts.values())
    return F(total**total, prod(v**v for v in counts.values()))


def conditional(table, axes, given):
    return entropy(table, axes + given) / entropy(table, given)


def information(table, left, right, given):
    return conditional(table, left, given) / conditional(table, left, given + right)


for _ in range(30):
    # X,F,W_left,W_right,B,event
    table = {r: rng.randrange(1, 4) for r in product(range(2), repeat=6)}
    kept = {r: m for r, m in table.items() if r[5]}
    dropped = {r: m for r, m in table.items() if not r[5]}
    predictor = (2, 3, 4)
    mass = sum(table.values())
    check(
        information(kept, (0,), (1,), predictor)
        <= information(kept, (0, 2), (1, 3), (4,))
    )
    check(
        conditional(kept, (0,), predictor) * conditional(dropped, (0,), predictor)
        == conditional(table, (0,), predictor + (5,))
    )

    def cost(part):
        # q(X | W) varies with the first part of W.
        reference = prod(
            F(1 + int(row[0] == row[2]), 3) ** m for row, m in part.items()
        )
        return 1 / (conditional(part, (0,), predictor) * reference)

    check(
        cost(kept) * cost(dropped)
        == cost(table) * information(table, (0,), (5,), predictor)
    )
    check(1 <= cost(kept) <= cost(table) * (2**mass))
    check(
        cost(kept) * information(kept, (0,), (1,), predictor)
        == cost(kept)
        * conditional(kept, (0,), predictor)
        / conditional(kept, (0,), predictor + (1,))
    )
    # Projecting onto d overlapping translates, not disjoint groups.
    for d in (1, 2, 3, 4, 5):
        pattern = rng.sample(range(5), d)
        translations = [tuple((x + y) % 5 for y in pattern) for x in range(5)]
        check(
            prod(conditional(table, sub, (5,)) for sub in translations)
            >= conditional(table, tuple(range(5)), (5,)) ** d
        )
    for left, right in combinations(range(5), 2):
        check(information(table, (left,), (right,), (5,)) >= 1)

# Ball estimate, weight second moments, and adjacent Fourier thresholds.
for k in range(1, 513):
    check(3 * sum((k - 2 * j) ** 2 for j in range(k + 1)) == k * (k + 1) * (k + 2))
    check(F(54 * k, 25 * 8 * (k + 1)) < F(1, 2))
    check(F(8, k) * k / 16 <= F(1, 2))
check(F(1, 2) / (F(5, 6) ** 2 / 3) == F(54, 25))
print(f"PASS {checks} exact assertions")
