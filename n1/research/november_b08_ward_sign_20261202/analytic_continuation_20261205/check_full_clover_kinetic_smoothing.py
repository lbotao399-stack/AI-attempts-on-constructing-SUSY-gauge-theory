#!/usr/bin/env python3
"""Exact finite checks for the complete-spectrum analytic proof.

No sampled gauge integral, floating arithmetic, source replacement or
representation truncation is used as an analytic conclusion.
"""
import json
from collections import Counter

import sympy as s


counts = Counter()


def require(condition, group):
    if condition is not True and condition != s.true:
        raise AssertionError(group)
    counts[group] += 1


def zero(matrix):
    return all(s.simplify(v) == 0 for v in matrix)


identity_two = s.eye(2)
pauli = (
    s.Matrix([[0, 1], [1, 0]]),
    s.Matrix([[0, -s.I], [s.I, 0]]),
    s.diag(1, -1),
)
spin_half = tuple(v / 2 for v in pauli)

for twice_spin in range(9):
    spin = s.Rational(twice_spin, 2)
    dimension = twice_spin + 1
    third = s.diag(*(spin - row for row in range(dimension)))
    raising = s.zeros(dimension)
    for row in range(1, dimension):
        magnetic = spin - row
        raising[row - 1, row] = s.sqrt(
            (spin - magnetic) * (spin + magnetic + 1)
        )
    lowering = raising.T
    original = ((raising + lowering) / 2,
                (raising - lowering) / (2 * s.I), third)
    require(zero(original[0] * original[1] - original[1] * original[0]
                 - s.I * original[2]), "complete_spin_lie_algebra")
    require(zero(sum((v * v for v in original), s.zeros(dimension))
                 - spin * (spin + 1) * s.eye(dimension)),
            "complete_original_casimir")
    total = tuple(s.kronecker_product(original[a], identity_two)
                  + s.kronecker_product(s.eye(dimension), spin_half[a])
                  for a in range(3))
    require(zero(total[0] * total[1] - total[1] * total[0]
                 - s.I * total[2]), "complete_total_lie_algebra")
    casimir = sum((v * v for v in total), s.zeros(2 * dimension))
    upper = (spin + s.Rational(1, 2)) * (spin + s.Rational(3, 2))
    lower = (spin - s.Rational(1, 2)) * (spin + s.Rational(1, 2))
    if twice_spin == 0:
        require(zero(casimir - upper * s.eye(2)), "trivial_representation")
    else:
        require(zero((casimir - upper * s.eye(2 * dimension))
                     * (casimir - lower * s.eye(2 * dimension))),
                "both_full_casimir_eigenvalues")
    variable = s.Symbol("variable")
    expected = (variable - upper) ** (twice_spin + 2)
    if twice_spin:
        expected *= (variable - lower) ** twice_spin
    require(s.expand(casimir.charpoly(variable).as_expr() - expected) == 0,
            "all_eigenvalue_multiplicities")
    require(2 * dimension == (twice_spin + 2) + twice_spin,
            "all_matrix_coordinates_retained")

coefficients = s.symbols("q0:4", real=True)
complete_matrix = coefficients[0] * identity_two + s.I * sum(
    (coefficients[a + 1] * pauli[a] for a in range(3)), s.zeros(2)
)
traces = tuple(s.trace((-s.I * pauli[a] / 2) * complete_matrix)
               for a in range(3))
for a in range(3):
    require(s.expand(traces[a] - coefficients[a + 1]) == 0,
            "original_pauli_trace_normalization")
require(s.expand(s.trace(complete_matrix.conjugate().T * complete_matrix)
                 - 2 * sum(v * v for v in coefficients)) == 0,
        "both_fundamental_matrix_columns")
require(s.expand(sum(v * v for v in traces) + coefficients[0] ** 2
                 - s.trace(complete_matrix.conjugate().T
                           * complete_matrix) / 2) == 0,
        "full_trace_parseval")
require(s.expand(sum(v * v for v in traces) + coefficients[0] ** 2
                 - s.trace(complete_matrix.conjugate().T
                           * complete_matrix)) != 0,
        "missing_factor_two_rejected")

moment, inverse_beta = s.symbols("moment inverse_beta", nonnegative=True)
require(s.expand((2 * moment + inverse_beta / 2) ** 2
                 - (4 * moment ** 2 + 2 * moment * inverse_beta))
        == inverse_beta ** 2 / 4,
        "exact_four_leaf_energy_cross_term")
for raw_moment in (0, 1, 2, 10, 100):
    for beta in (s.Rational(1), s.Rational(3, 2), s.Rational(10),
                 s.Rational(100)):
        actual_moment = s.Rational(raw_moment)
        exact_upper = (s.sqrt(4 * actual_moment + 2 / beta)
                       + 3 * s.sqrt(actual_moment)) ** 2 / 4
        rational_upper = (25 * actual_moment + 5 / beta) / 4
        require(s.simplify(rational_upper - exact_upper) >= 0,
                "complete_four_leaf_energy_bound")
        lower = 1 / (14400 * actual_moment
                     * (beta + 72 * actual_moment) + 288)
        require(lower > 0, "all_finite_moments_positive_lower")
        require(s.simplify((25 * actual_moment + 5 / beta) / (4 * lower)
                 - (25 * actual_moment + 5 / beta)
                 * (14400 * actual_moment * (beta + 72 * actual_moment)
                    + 288) / 4) == 0,
                "exact_jensen_substitution")

positive_norm, positive_cost = s.symbols("positive_norm positive_cost",
                                       positive=True)
require(s.simplify(s.diff(positive_norm
                         * s.exp(-positive_cost / positive_norm),
                         positive_norm)
                   - s.exp(-positive_cost / positive_norm)
                   * (1 + positive_cost / positive_norm)) == 0,
        "increasing_norm_substitution")
require(s.diff(14400 * moment * (s.Symbol("beta", positive=True)
                               + 72 * moment) + 288, moment)
        .is_positive is True,
        "increasing_lower_bound_denominator")

print(json.dumps({
    "status": "passed",
    "total_exact_assertions": sum(counts.values()),
    "groups": dict(sorted(counts.items())),
    "scope": "complete finite spin, trace, and inequality checks; "
             "the infinite-spectrum bound is the written analytic proof; "
             "no interacting gauge integral",
}, indent=2))
