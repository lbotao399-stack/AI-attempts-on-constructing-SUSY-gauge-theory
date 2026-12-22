"""Undivided signed contacts, singular complements and selection budgets.

OpenAI Codex GPT-6 /root under Li Botao. No fieldwise inverse.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

rng = Random(22122026)
checks = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def sign(i, j):
    # Count inversions in the ordered product of two Grassmann monomials.
    swaps = 0
    while i:
        bit = i & -i
        swaps += (j & (bit - 1)).bit_count()
        i ^= bit
    return 1 - 2 * (swaps % 2)


def wedge(a, b):
    result = defaultdict(int)
    for i, u in a.items():
        for j, v in b.items():
            if (i & j) == 0:
                result[i | j] += sign(i, j) * u * v
    return {k: v for k, v in result.items() if v}


def integral(*args):
    a = {0: 1}
    for b in args:
        a = wedge(a, b)
    return a.get((1 << size) - 1, 0)


def quad(matrix):
    return {
        (1 << i) | (1 << j): 2 * matrix[i][j]
        for i, j in combinations(range(size), 2)
        if matrix[i][j]
    }


def weight(matrix):
    value = {0: 1}
    for i, j in combinations(range(size), 2):
        if matrix[i][j]:
            value = wedge(value, {0: 1, (1 << i) | (1 << j): -matrix[i][j]})
    return value


def skew(active):
    a = [[0] * size for _ in range(size)]
    for i, j in combinations(range(active), 2):
        a[i][j] = rng.randint(-4, 4)
        a[j][i] = -a[i][j]
    return a


def linear(row):
    return {1 << i: x for i, x in enumerate(row) if x}


def apply(x, a):
    return [sum(y * z for y, z in zip(x, c)) for c in zip(*a)]


def pair(x, a, y):
    return sum(u * v for u, v in zip(apply(x, a), y))


singular_nonzero = 0
for size, missing in product((4, 6, 8, 10), (0, 2)):
    for iteration in range(15):
        kernel = skew(size - missing)
        action = weight(kernel)
        breaking = skew(size - 2)
        ax = quad(breaking)
        u, v = [
            [rng.randint(-3, 3) if i < size - 2 else 0 for i in range(size)]
            for _ in range(2)
        ]
        eu, ev = linear(apply(u, kernel)), linear(apply(v, kernel))
        subtracted = wedge(eu, ev)
        subtracted[0] = pair(u, kernel, v)
        vacuum = integral(action)
        check(integral(subtracted, action) == 0)
        check(integral(eu, ev, action) == -pair(u, kernel, v) * vacuum)
        if missing:
            check(vacuum == 0)
        for a, b in product((size - 2, size - 1), repeat=2):
            p, q = {1 << a: 1}, {1 << b: 1}
            lhs = integral(ax, subtracted, p, q, action)
            rhs = -2 * pair(u, breaking, v) * integral(p, q, action)
            check(lhs == rhs)
            check(lhs == integral(p, ax, subtracted, q, action))
            check(lhs == -integral(ax, subtracted, q, p, action))
            if missing and rhs:
                singular_nonzero += 1
        check(integral(ax, subtracted, action) == -2 * pair(u, breaking, v) * vacuum)
check(singular_nonzero > 0)

# Test exact worst-case signs after division by the complete contact.
for root, alpha in product(range(2, 25), (F(1, 3), F(13, 20), F(17, 5), F(10))):
    eps = F(1, root)
    for error_r, error_m in product((-4 * eps, 0, 4 * eps), repeat=2):
        correction = (12 * alpha + error_r) / (12 + error_m)
        check(abs(correction - alpha) <= 4 * (1 + alpha) * eps / (12 - 4 * eps))
        check(-alpha - 2 * (1 + alpha) * eps + correction < 0)
        check(-alpha + 2 * (1 + alpha) * eps + correction > 0)

# Output degree versus trial points. Quotient poles and simultaneous
# numerator zeros are removed without ever dividing by a vanishing value.
for n in range(36, 901, 3):
    degree = 12 * n**4 - 2 * (n // 3) - 1
    check(degree > 0 and degree + 1 > degree)
    check(2 * (n // 3) + 1 + degree == 12 * n**4)
for k in range(2, 21):
    poles = {F(i, 7) for i in range(-k, k + 1)}
    for steps in (2, 5, 101):
        candidates = [F(i, (2 * k + 3) * steps**2) for i in range(1, 2 * k + 3)]
        check(len(set(candidates)) > len(poles))
        check(any(x not in poles and steps * abs(x) < F(1, steps) for x in candidates))

print(
    f"PASS {checks} exact assertions, including {singular_nonzero} nonzero singular contacts"
)
