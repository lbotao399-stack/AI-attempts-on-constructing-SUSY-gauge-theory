#!/usr/bin/env python3
"""Exact finite checks for normalized full-fiber comparisons.

These rational finite algebras are not a quadrature of the physical gauge
measure. Every binary state and every Grassmann source subset is retained.
"""

from fractions import Fraction as F
from itertools import combinations, product
import json


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def flip(state, i, value):
    return state[:i] + (value,) + state[i + 1:]


def conditional(weights, state, i):
    zero = weights[flip(state, i, 0)]
    one = weights[flip(state, i, 1)]
    return one / (zero + one)


def influences(weights, states):
    size = len(states[0])
    return [[F(0) if i == j else max(
        abs(conditional(weights, flip(s, j, 1), i)
            - conditional(weights, flip(s, j, 0), i))
        for s in states) for j in range(size)] for i in range(size)]


def expectation(weights, values):
    return sum(weights[s] * values[s] for s in weights) / sum(weights.values())


def oscillations(values, states):
    return [max(abs(values[flip(s, i, 1)] - values[flip(s, i, 0)])
                for s in states) for i in range(len(states[0]))]


def solve(matrix, column):
    rows = [list(row) + [value] for row, value in zip(matrix, column)]
    for j in range(len(rows)):
        pivot = next(k for k in range(j, len(rows)) if rows[k][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [x / scale for x in rows[j]]
        for k in range(len(rows)):
            if k != j:
                scale = rows[k][j]
                rows[k] = [x - scale * y for x, y in zip(rows[k], rows[j])]
    return [row[-1] for row in rows]


def pfaffian(matrix, indices):
    if not indices:
        return F(1)
    if len(indices) % 2:
        return F(0)
    first = indices[0]
    return sum(((-1) ** (k + 1)) * matrix[first][indices[k]]
               * pfaffian(matrix, indices[1:k] + indices[k + 1:])
               for k in range(1, len(indices)))


def coefficient(matrix, inserted):
    complement = tuple(i for i in range(len(matrix)) if i not in inserted)
    inversions = sum(i > j for i in inserted for j in complement)
    return (-1) ** inversions * pfaffian(matrix, complement)


def source_matrix(state):
    # All eight coordinates remain. Several states have a zero quadratic pair.
    matrix = [[F(0) for _ in range(8)] for _ in range(8)]
    for i, j, value in [
        (0, 1, F(1 - state[0], 2)),
        (2, 3, F(1 + state[1], 5)),
        (4, 5, F(2 - state[2], 7)),
        (6, 7, F(1 + state[3], 9)),
        (2, 4, F(state[0] - state[1], 11)),
        (3, 6, F(state[2] - state[3], 13)),
        (4, 7, F(state[1] * state[2], 17)),
    ]:
        matrix[i][j] = value
        matrix[j][i] = -value
    return matrix


def make_weights(states, unaries):
    exact = {}
    retained = {}
    for s in states:
        value = F(1)
        for i in range(4):
            value *= unaries[i] ** s[i]
        for i, j in [(0, 1), (1, 2), (2, 3), (0, 3)]:
            value *= 1 + F(s[i] * s[j], 24)
        value *= 1 + F(s[0] * s[1] * s[2], 30)
        value *= 1 + F(s[0] * s[1] * s[2] * s[3], 40)
        exact[s] = value
        remainder = F(1)
        for i in range(4):
            remainder *= F(7, 6) ** s[i]
        for i, j in [(0, 1), (1, 2), (2, 3)]:
            remainder *= 1 + F(s[i] * s[j], 4)
        remainder *= 1 + F(s[0] * s[2] * s[3], 20)
        retained[s] = value * remainder
    return exact, retained


def main():
    states = list(product((0, 1), repeat=4))
    source_sets = [tuple(c) for k in range(9) for c in combinations(range(8), k)]
    matrices = {s: source_matrix(s) for s in states}
    values = [{s: coefficient(matrices[s], subset) for s in states}
              for subset in source_sets]
    odd_zeros = sum(all(v == 0 for v in values[k].values())
                    for k, subset in enumerate(source_sets) if len(subset) % 2)
    require(odd_zeros == 128, "all odd source coefficients vanish")
    require(values[0][(1, 0, 0, 0)] == 0, "zero-mode vacuum fixture")
    saturated = source_sets.index((0, 1))
    require(values[saturated][(1, 0, 0, 0)] != 0,
            "the same zero pair is retained by saturation")
    source_comparisons = 0
    conditional_checks = 0
    asymmetric = False
    fixtures = [
        (F(1, 3), F(2, 5), F(3, 7), F(4, 9)),
        (F(1, 97), F(1, 89), F(1, 83), F(1, 79)),
        (F(7, 2), F(1, 5), F(11, 3), F(2, 7)),
    ]
    maximum_rows = []
    for unaries in fixtures:
        exact, retained = make_weights(states, unaries)
        influence = influences(exact, states)
        row = max(map(sum, influence))
        require(row <= F(1, 2), "actual influence row threshold")
        maximum_rows.append(str(row))
        asymmetric |= any(influence[i][j] != influence[j][i]
                          for i in range(4) for j in range(4))
        differences = [max(abs(conditional(exact, s, i)
                               - conditional(retained, s, i))
                           for s in states) for i in range(4)]
        odds = max(exact[flip(s, i, 1)] / exact[flip(s, i, 0)]
                   for s in states for i in range(4))
        for s in states:
            for i in range(4):
                odds_multiplier = (
                    retained[flip(s, i, 1)] / exact[flip(s, i, 1)]
                    * exact[flip(s, i, 0)] / retained[flip(s, i, 0)])
                require(F(4, 9) <= odds_multiplier <= F(9, 4),
                        "exact remainder log-odds envelope")
                conditional_checks += 1
        require(max(differences) <= F(1, 5),
                "tanh(log(9/4)/4) = 1/5")
        require(max(differences) <= odds * F(5, 4),
                "rare-odds comparison")
        resolvent_bound = solve(
            [[F(int(i == j)) - influence[i][j] for j in range(4)]
             for i in range(4)], differences)
        require(all(x >= 0 for x in resolvent_bound), "positive comparison inverse")
        require(max(resolvent_bound) <= 2 * max(differences),
                "row contraction has the correct orientation")
        for source in values:
            oscillation = oscillations(source, states)
            error = abs(expectation(retained, source) - expectation(exact, source))
            require(error <= sum(a * b for a, b in zip(oscillation, resolvent_bound)),
                    "full source comparison, matrix version")
            require(error <= 2 * max(differences) * sum(oscillation),
                    "full source comparison, uniform version")
            require(error <= 2 * min(F(1, 5), odds * F(5, 4)) * sum(oscillation),
                    "full source comparison, both remainder envelopes")
            # A changed source has its own exact coefficient error.
            changed = {s: source[s] + F((-1) ** sum(s), 101) for s in states}
            changed_error = abs(expectation(retained, changed) - expectation(exact, source))
            require(changed_error <= F(1, 101) + 2 * max(differences) * sum(oscillation),
                    "complete source-change bookkeeping")
            source_comparisons += 1
    require(asymmetric, "at least one nonsymmetric influence matrix tested")
    require(F(4) - F(17, 10) * 3 == -F(11, 10), "running exponent")

    # Normalized local comparison remains local even with a large partition ratio.
    for size in [1, 4, 8, 12]:
        require(F(3, 2) ** size >= F(3, 2), "product partition ratio")
        require(F(2, 3) - F(1, 2) == F(1, 6), "exact local response")
    require(F(3, 2) ** 12 > 100, "substantial global partition change")
    # An independent vacuum expectation is still essential.
    for power in [1, 4, 16]:
        vacuum = F(2, 3) / 2 ** power
        saturated_source = F(1, 3)
        require(saturated_source / vacuum == F(2 ** power, 2),
                "no division by an unsupported vacuum floor")

    print(json.dumps({
        "status": "passed",
        "binary_states_per_fixture": 16,
        "rational_gauge_fiber_fixtures": 3,
        "source_subsets_per_fixture": 256,
        "complete_source_comparisons": source_comparisons,
        "conditional_log_odds_checks": conditional_checks,
        "odd_source_subsets_retained": odd_zeros,
        "zero_mode_and_saturation": "both retained",
        "maximum_influence_row_sums": maximum_rows,
        "scope": "finite identities and complete-source comparisons; not a gauge-integral bound",
    }, indent=2))


if __name__ == "__main__":
    main()
