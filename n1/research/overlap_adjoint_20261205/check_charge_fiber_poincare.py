#!/usr/bin/env python3
"""Exact replay of the new finite charge-fiber inequalities.

The non-product eight-state fixture is a finite probability-space check,
not a gauge configuration. No physical field is modeled or omitted by it.
The all-cutoff hypotheses and full source proof are in the companion note.
"""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import comb
from pathlib import Path


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def zero_matrix(n):
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def positive_ldl(matrix):
    """All exact LDL pivots, with no pivoting, of a symmetric matrix."""
    n = len(matrix)
    lower = zero_matrix(n)
    pivots = []
    for i in range(n):
        lower[i][i] = Fraction(1)
        pivot = matrix[i][i] - sum(
            lower[i][k] ** 2 * pivots[k] for k in range(i)
        )
        require(pivot > 0, f"nonpositive LDL pivot at {i}: {pivot}")
        pivots.append(pivot)
        for j in range(i + 1, n):
            lower[j][i] = (
                matrix[j][i]
                - sum(lower[j][k] * lower[i][k] * pivots[k] for k in range(i))
            ) / pivot
    for i in range(n):
        for j in range(n):
            rebuilt = sum(
                lower[i][k] * pivots[k] * lower[j][k]
                for k in range(min(i, j) + 1)
            )
            require(rebuilt == matrix[i][j], "LDL reconstruction mismatch")
    return pivots


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    counts = {}

    counts["shell_and_margin_identities"] = 0
    for k in range(1, 33):
        require((2 * k + 1) ** 4 - (2 * k - 1) ** 4 == 64 * k**3 + 16 * k,
                "four-dimensional shell count")
        counts["shell_and_margin_identities"] += 1
    require(64 * Fraction(13, 4) * 16 + 16 * 4 == 3392,
            "geometric-series constant")
    require(Fraction(3392, 4) == 848 and 2 * 848 == 1696,
            "all-beta spacing constant")
    require(2 * 3392 == 6784, "rare-charge threshold constant")
    require(156**2 == 24336 and 2 * 156**4 == 1184481792,
            "full resolvent and variance constants")
    require(Fraction(4) - Fraction(3) * Fraction(9, 5) == Fraction(-7, 5),
            "one-loop activation exponent")
    require(Fraction(-7, 5) + 3 * Fraction(7, 15) == 0,
            "activation tolerance endpoint")
    counts["shell_and_margin_identities"] += 6

    states = list(product((0, 1), repeat=3))
    index = {state: i for i, state in enumerate(states)}
    # All three pair factors and the genuine three-body factor are nontrivial.
    weights = {
        state: Fraction(1, 32) ** sum(state)
        * Fraction(2) ** (state[0] * state[1])
        * Fraction(3, 2) ** (state[1] * state[2])
        * Fraction(4, 3) ** (state[0] * state[2])
        * Fraction(5, 4) ** (state[0] * state[1] * state[2])
        for state in states
    }
    require(all(value > 0 for value in weights.values()), "missing fiber state")
    total = sum(weights.values())
    probabilities = [weights[state] / total for state in states]

    def changed(state, coordinate, value):
        result = list(state)
        result[coordinate] = value
        return tuple(result)

    def conditional_probability(state, coordinate):
        zero = weights[changed(state, coordinate, 0)]
        one = weights[changed(state, coordinate, 1)]
        return one / (zero + one)

    odds = []
    counts["conditional_odds_checks"] = 0
    for state in states:
        for coordinate in range(3):
            probability = conditional_probability(state, coordinate)
            ratio = weights[changed(state, coordinate, 1)] / weights[
                changed(state, coordinate, 0)
            ]
            require(probability / (1 - probability) == ratio, "odds mismatch")
            require(probability <= ratio, "probability not below odds")
            odds.append(ratio)
            counts["conditional_odds_checks"] += 1

    influence = zero_matrix(3)
    counts["conditional_influence_entries"] = 0
    for changed_coordinate in range(3):
        for resampled_coordinate in range(3):
            if changed_coordinate == resampled_coordinate:
                continue
            influence[changed_coordinate][resampled_coordinate] = max(
                abs(
                    conditional_probability(
                        changed(state, changed_coordinate, 1), resampled_coordinate
                    )
                    - conditional_probability(
                        changed(state, changed_coordinate, 0), resampled_coordinate
                    )
                )
                for state in states
            )
            counts["conditional_influence_entries"] += 1
    row_sums = [sum(row) for row in influence]
    column_sums = [sum(influence[i][j] for i in range(3)) for j in range(3)]
    require(max(row_sums + column_sums) <= Fraction(1, 2),
            "Dobrushin contraction not met")

    generator = zero_matrix(len(states))
    for state in states:
        i = index[state]
        for coordinate in range(3):
            probability = conditional_probability(state, coordinate)
            flip = changed(state, coordinate, 1 - state[coordinate])
            rate = probability if state[coordinate] == 0 else 1 - probability
            generator[i][index[flip]] += rate
            generator[i][i] -= rate
    energy = [
        [-probabilities[i] * generator[i][j] for j in range(len(states))]
        for i in range(len(states))
    ]
    covariance = [
        [
            (probabilities[i] if i == j else Fraction(0))
            - probabilities[i] * probabilities[j]
            for j in range(len(states))
        ]
        for i in range(len(states))
    ]
    poincare = [
        [2 * energy[i][j] - covariance[i][j] for j in range(len(states))]
        for i in range(len(states))
    ]
    require(all(sum(row) == 0 for row in generator), "generator row sum")
    require(all(sum(row) == 0 for row in energy), "Dirichlet kernel")
    require(all(sum(row) == 0 for row in poincare), "Poincare kernel")
    require(all(energy[i][j] == energy[j][i]
                for i in range(len(states)) for j in range(len(states))),
            "heat-bath reversibility")
    # Constant shifts do not change either quadratic form. Fix the value at
    # state 000 to zero; this principal form represents every equivalence class.
    pivots = positive_ldl([row[1:] for row in poincare[1:]])
    counts["positive_poincare_ldl_pivots"] = len(pivots)

    counts["dirichlet_identities"] = 0
    for power in range(1, 5):
        values = [Fraction((i + 1) ** power, 7**power) for i in range(len(states))]
        quadratic = sum(
            values[i] * energy[i][j] * values[j]
            for i in range(len(states)) for j in range(len(states))
        )
        conditional = Fraction(0)
        for state in states:
            for coordinate in range(3):
                probability = conditional_probability(state, coordinate)
                difference = (
                    values[index[changed(state, coordinate, 1)]]
                    - values[index[changed(state, coordinate, 0)]]
                )
                conditional += weights[state] / total * probability * (1 - probability) \
                    * difference**2
        require(quadratic == conditional, "conditional Dirichlet identity")
        counts["dirichlet_identities"] += 1

    sector_weights = [sum(weights[state] for state in states if sum(state) == k)
                      for k in range(4)]
    counts["sector_edge_count_identities"] = 0
    for k in range(3):
        edge_sum = sum(
            weights[changed(state, coordinate, 1)]
            for state in states if sum(state) == k
            for coordinate in range(3) if state[coordinate] == 0
        )
        require(edge_sum == (k + 1) * sector_weights[k + 1],
                "upward edge multiplicity")
        ratio = sector_weights[k + 1] / sector_weights[k]
        require(min(odds) * Fraction(3 - k, k + 1) <= ratio
                <= max(odds) * Fraction(3 - k, k + 1),
                "finite-energy sector ratio")
        counts["sector_edge_count_identities"] += 1
    expected_count = sum(probabilities[i] * sum(state) for i, state in enumerate(states))
    any_success = 1 - probabilities[index[(0, 0, 0)]]
    require(any_success <= expected_count <= 3 * max(odds), "rare-fiber bound")

    counts["full_contact_binomial_identities"] = 0
    for width in (3, 9, 27, 81, 243):
        for k in range(13):
            complete_sum = sum(
                comb(k, j) * Fraction(width - 3, 2 * width) ** j
                * Fraction(2, width) ** (k - j)
                for j in range(k + 1)
            )
            require(complete_sum == Fraction(width + 1, 2 * width) ** k,
                    "omitted physical contact or row factor")
            counts["full_contact_binomial_identities"] += 1

    proof = Path(__file__).with_name("charge_fiber_poincare_and_source_control.md")
    result = {
        "status": "pass",
        "arithmetic": "exact rational; no floating-point eigenvalue tests",
        "proof_sha256": sha256(proof.read_bytes()).hexdigest(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "counts": counts,
        "fixture": {
            "states": len(states),
            "all_states_positive": True,
            "pair_and_three_body_interactions": True,
            "odds_min": str(min(odds)),
            "odds_max": str(max(odds)),
            "max_influence_row_sum": str(max(row_sums)),
            "max_influence_column_sum": str(max(column_sums)),
            "poincare_constant": 2,
            "psd_certificate": "seven positive exact LDL pivots and constant kernel",
        },
        "scope": "finite discrete replay; no gauge fixture or original Z0 lower bound inferred",
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
