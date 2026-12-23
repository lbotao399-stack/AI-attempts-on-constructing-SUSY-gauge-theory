"""Finite rational checks for the zero-mass volume comparison.

Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
These checks test identities and counterexamples, not uniform limits.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

checks = Counter()


def check(topic, value):
    if not value:
        raise AssertionError((topic, checks[topic]))
    checks[topic] += 1


# Four bits X,Y,B,U. B alone specifies the two pure reference kernels.
# Exponentiate conditional information times the total integer mass,
# leaving only products of rational numbers.
states = list(product(range(2), repeat=4))


def margin(weights, state, bits):
    return sum(
        n for z, n in zip(states, weights) if all(z[i] == state[i] for i in bits)
    )


def conditional(weights, state, slots, given):
    return F(margin(weights, state, slots + given), margin(weights, state, given))


def expectation_product(weights, function):
    return prod(function(z) ** n for z, n in zip(states, weights) if n)


def cost(weights, slots, given):
    return expectation_product(
        weights,
        lambda z: conditional(weights, z, slots, given)
        / prod(F(1 + (z[i] == z[2]), 3) for i in slots),
    )


def information(weights):
    return expectation_product(
        weights,
        lambda z: conditional(weights, z, (0, 1), (2, 3))
        / conditional(weights, z, (0,), (2, 3))
        / conditional(weights, z, (1,), (2, 3)),
    )


for index in range(34):
    weights = [
        (1 + i * i + 3 * i * index + index // 2) % (4 + index % 3) for i in range(16)
    ]
    if not sum(weights):
        continue
    joint = cost(weights, (0, 1), (2, 3))
    sibling = cost(weights, (0,), (1, 2, 3)) * cost(weights, (1,), (0, 2, 3))
    marginal = cost(weights, (0,), (2, 3)) * cost(weights, (1,), (2, 3))
    local = cost(weights, (0,), (2,)) * cost(weights, (1,), (2,))
    info = information(weights)
    check("chain identity", sibling == joint * info)
    check("conditional product", joint == marginal * info)
    check("local marginal", 1 <= local <= marginal <= joint)
    # Entropy with respect to Haar bits. Keep U as an unassigned link
    # when taking the product of the first three marginals.
    global_haar = expectation_product(
        weights, lambda z: 16 * conditional(weights, z, (0, 1, 2, 3), ())
    )
    first = expectation_product(
        weights,
        lambda z: prod(2 * conditional(weights, z, (i,), ()) for i in range(3)),
    )
    residual = expectation_product(
        weights,
        lambda z: 2
        * conditional(weights, z, (0, 1, 2, 3), ())
        / prod(conditional(weights, z, (i,), ()) for i in range(3)),
    )
    check("leftover Haar link", global_haar == first * residual and residual >= 1)

equal = [int(x == y) for x, y, _, _ in states]
check(
    "full-exterior counterexample",
    cost(equal, (0,), (1, 2, 3)) * cost(equal, (1,), (0, 2, 3))
    > cost(equal, (0, 1), (2, 3)),
)

# Stopping before singletons. Include the wrap gap and every residue.
for length in (3, 7, 11):
    for depth in range(1, 7):
        size = 2 ** (depth + 3)
        period = 8 * length * size
        radius = (2**depth - 1) * length + 1
        for level in range(depth + 1):
            step = 2**level
            for residue in range(step):
                starts = [2 * length * i for i in range(residue, size, step)]
                for x, y in zip(starts, starts[1:] + [period + starts[0]]):
                    gap = y - x - length + 1
                    check("split separation", gap >= step * length)
                    if level == depth:
                        check("no sibling in local exterior", gap > radius + 1)

for size in range(1, 89):
    for limit in range(1, size + 3):
        count = sum(comb(size, i) for i in range(min(limit, size) + 1))
        weight = F(limit, size + limit)
        check("subset tilt", count * weight**limit <= (1 + weight) ** size)

for beta in (2, 4, 8, 32):
    inverse_a = 3**beta
    j_aux = inverse_a**6
    for power in (13, 27, 161):
        period = inverse_a**power
        volume = period**4
        for distance in (beta, beta**2, 2 * inverse_a**2):
            for r in (1, 3, 8):
                degree = (volume + beta**6 - 1) // beta**6
                count = (16 * r * degree + distance - 1) // distance
                check(
                    "ambient volume drops out",
                    12 * volume * (1 + j_aux)
                    <= count * (1 + j_aux) * distance * beta**6,
                )

check("dominating rare-event power", F(1, 8) - F(3, 2) + F(4, 3) == -F(1, 24))
for tree_allowed in (False, True):
    threshold = F(1, 20) if tree_allowed else F(1, 10)
    target = -F(1, 100) if tree_allowed else -F(1, 50)
    for left, right in product(range(3 + tree_allowed), repeat=2):
        ends = (left != 3) + (right != 3)
        if ends:
            check("pair exponent", threshold - ends * F(3, 50) <= target)
        else:
            check("retained tree pair", tree_allowed)
check("wrong threshold counterexample", F(1, 10) - F(3, 50) == F(1, 25))

# Ray and grid. For a candidate time and a fixed other run the
# admissible endpoint time has a bounded number of integer values.
for steps in (12, 23, 57, 81):
    for anchor in (-9, 0, 17):
        candidates = range((steps + 2) // 3, 2 * steps // 3 + 1)
        for step in candidates:

            def tick(t):
                return (2 * (step - 1) * (t - anchor) + steps) // (2 * steps) + anchor

            multiplicities = Counter(tick(t) for t in range(-200, 201))
            check("one line constraint", max(multiplicities.values()) <= 5)
        for side in (-1, 1):
            for distance in (7 * steps, 18 * steps + 1):
                times = [
                    anchor + (2 * (step - 1) * side * distance + steps) // (2 * steps)
                    for step in candidates
                ]
                check("distinct ray lines", len(set(times)) == len(times))


# Rational overlap circle with the real charge J on each spin pair.
# On each quartet D=c I+s K, K=diag(J,-J), C swaps the spin pairs
# with opposite signs. K^T C=C K and c^2+s^2=c hold exactly.
def matmul(x, y):
    return [
        [sum(u * v for u, v in zip(row, column)) for column in zip(*y)] for row in x
    ]


def transpose(x):
    return list(map(list, zip(*x)))


def block_diagonal(x, y):
    return [row + [0] * len(y) for row in x] + [[0] * len(x) + row for row in y]


def circle(t):
    c, s = F(t * t, 1 + t * t), F(t, 1 + t * t)
    return [[c, s, 0, 0], [-s, c, 0, 0], [0, 0, c, -s], [0, 0, s, c]]


def negative_inverse(t):
    return [[-x / F(t * t, 1 + t * t) for x in row] for row in transpose(circle(t))]


def paired_matrix(physical, rows, paired):
    return [z + [-x for x in col] for z, col in zip(physical, zip(*rows))] + [
        x + y for x, y in zip(rows, paired)
    ]


def pfaffians(matrix):
    @lru_cache(None)
    def pf(indices):
        if not indices:
            return F(1)
        return sum(
            (-1) ** (k + 1)
            * matrix[indices[0]][indices[k]]
            * pf(indices[1:k] + indices[k + 1 :])
            for k in range(1, len(indices))
            if matrix[indices[0]][indices[k]]
        )

    return pf


charge4 = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]
charge = block_diagonal(charge4, charge4)
zero4 = [[0] * 4 for _ in range(4)]
zero8 = [[0] * 8 for _ in range(8)]
for low in (0, 1):
    for high in (2, 5):
        d = block_diagonal(circle(low), circle(high))
        kernel = matmul(charge, d)
        high_covariance = matmul(block_diagonal(zero4, negative_inverse(high)), charge)
        check("charge skew", transpose(kernel) == [[-x for x in row] for row in kernel])
        check(
            "high inverse",
            matmul(kernel, high_covariance)
            == [[int(i == j and i >= 4) for j in range(8)] for i in range(8)],
        )
        check(
            "overlap circle",
            matmul(transpose(d), d)
            == [[F(d[i][j] + d[j][i], 2) for j in range(8)] for i in range(8)],
        )
        for trees in (set(), {0, 2}, {1, 2, 4, 7}):
            rows = [
                [int(i == j) + ((i + 3 * j + i * j + 2) % 5 - 2) for j in range(8)]
                for i in range(8)
            ]
            projected = [
                [x if i in trees or j < 4 else 0 for j, x in enumerate(row)]
                for i, row in enumerate(rows)
            ]
            correction = matmul(matmul(rows, high_covariance), transpose(rows))
            for i, j in product(trees, repeat=2):
                correction[i][j] = 0
            raw = pfaffians(paired_matrix(kernel, rows, zero8))
            filtered = pfaffians(paired_matrix(kernel, projected, zero8))
            restored = pfaffians(paired_matrix(kernel, projected, correction))
            difference = False
            saturated = False
            for degree in range(0, 9, 2):
                for selected in combinations(range(8, 16), degree):
                    indices = tuple(range(8)) + selected
                    check("undivided restoration", raw(indices) == restored(indices))
                    if low == 0 and degree < 4:
                        check("zero before saturation", raw(indices) == 0)
                    if low == 0 and degree == 4:
                        check("first saturation", raw(indices) == filtered(indices))
                        saturated |= raw(indices) != 0
                    difference |= raw(indices) != filtered(indices)
            check("active high correction", difference)
            if low == 0:
                check("nonempty quartet", saturated)

print("PASS", sum(checks.values()), "exact assertions")
print(dict(checks))
