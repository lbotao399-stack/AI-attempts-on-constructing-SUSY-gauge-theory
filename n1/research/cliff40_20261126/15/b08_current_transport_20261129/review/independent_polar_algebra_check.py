#!/usr/bin/env python3
"""Exact full auxiliary matrices supporting the independent polar calculation.

No gauge integral, physical representation cutoff, or new primary check group.
"""
from pathlib import Path
import hashlib
import json

import sympy as sp


HERE = Path(__file__).resolve().parent
assertions = 0


def require(value):
    global assertions
    assert value
    assertions += 1


def zero(matrix):
    return all(sp.simplify(x) == 0 for x in matrix)


def squared_hs(matrix):
    return sp.simplify(sp.trace(matrix.conjugate().T * matrix))


multiplier_two = sp.Matrix([[12, 7], [7, 6]])
kinetic_half_two = sp.diag(1, 2)
polar_two = sp.Matrix([[24, -7], [7, 24]]) / 25
absolute_two = sp.Matrix([[386, 252], [252, 239]]) / 25
diagonalizer_two = sp.Matrix([[4, -3], [3, 4]]) / 5
multiplier = sp.kronecker_product(multiplier_two, multiplier_two)
kinetic_half = sp.kronecker_product(kinetic_half_two, kinetic_half_two)
polar = sp.kronecker_product(polar_two, polar_two)
absolute = sp.kronecker_product(absolute_two, absolute_two)
diagonalizer = sp.kronecker_product(diagonalizer_two, diagonalizer_two)
derivative = sp.kronecker_product(sp.I * sp.diag(1, -1), sp.eye(2))
derivative += 3 * sp.kronecker_product(sp.eye(2), sp.I * sp.diag(1, -1))
operator = kinetic_half * multiplier
require(zero(polar.conjugate().T * polar - sp.eye(4)))
require(zero(operator - polar * absolute))
require(zero(derivative * kinetic_half - kinetic_half * derivative))
require(zero(absolute - diagonalizer * sp.diag(529, 46, 46, 4) * diagonalizer.T))
require(all(value > 0 for value in absolute.eigenvals()))

multiplier_derivative = derivative * multiplier - multiplier * derivative
logarithmic_coefficient = multiplier.inv() * multiplier_derivative
connection = polar.conjugate().T * (derivative * polar - polar * derivative)
require(zero(connection.conjugate().T + connection))
require(zero(
    absolute * connection + connection * absolute
    - absolute * logarithmic_coefficient
    + logarithmic_coefficient.conjugate().T * absolute
))

# A finite exact point on the same complete unitary orbit. No infinitesimal
# approximation or least-eigenvalue bound is used by this calculation.
flow_two = sp.diag((3 + 4 * sp.I) / 5, (3 - 4 * sp.I) / 5)
flow = sp.kronecker_product(flow_two, flow_two ** 3)
require(zero(flow.conjugate().T * flow - sp.eye(4)))
shifted_multiplier = flow * multiplier * flow.conjugate().T
shifted_absolute = flow * absolute * flow.conjugate().T
shifted_polar = flow * polar * flow.conjugate().T
relative_unitary_difference = shifted_polar.conjugate().T * polar - sp.eye(4)
multiplier_difference = shifted_multiplier - multiplier
require(zero(
    shifted_absolute * relative_unitary_difference
    + relative_unitary_difference * absolute
    + shifted_absolute * shifted_multiplier.inv() * multiplier_difference
    - multiplier_difference * multiplier.inv() * absolute
))

eigenvalues = [sp.Integer(529), sp.Integer(46), sp.Integer(46), sp.Integer(4)]
coefficient_in_basis = diagonalizer.T * logarithmic_coefficient * diagonalizer
connection_in_basis = diagonalizer.T * connection * diagonalizer
for row in range(4):
    for column in range(4):
        left_weight = eigenvalues[row] / (eigenvalues[row] + eigenvalues[column])
        right_weight = 1 - left_weight
        left_entry = coefficient_in_basis[row, column]
        right_entry = sp.conjugate(coefficient_in_basis[column, row])
        predicted = left_weight * left_entry - right_weight * right_entry
        require(sp.simplify(connection_in_basis[row, column] - predicted) == 0)
        # This equality verifies the full nonnegative convexity remainder.
        remainder = (
            left_weight * sp.Abs(left_entry) ** 2
            + right_weight * sp.Abs(right_entry) ** 2
            - sp.Abs(predicted) ** 2
            - left_weight * right_weight * sp.Abs(left_entry + right_entry) ** 2
        )
        require(sp.simplify(remainder) == 0)

weights_checked = []
for left_power, right_power in [(0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (1, 2), (2, 1), (2, 2)]:
    left = absolute ** left_power
    right = absolute ** right_power
    observed = squared_hs(left * connection * right)
    bound = squared_hs(left * logarithmic_coefficient * right)
    bound += squared_hs(left * logarithmic_coefficient.conjugate().T * right)
    require(sp.simplify(bound - observed) >= 0)
    weights_checked.append([left_power, right_power])

require(sp.Rational(6 * 2592, 2591) + sp.Rational(31, 2) < 22)

receipt = {
    "author": "ChatGPT, GPT-6 Astra Pro, /root/acceptance_audit",
    "input_commit": "5adae318448dc7b80b2eb4d7273e38c138725f3f",
    "status": "passed",
    "auxiliary_dimension": 4,
    "all_auxiliary_states_and_matrix_entries_retained": True,
    "exact_assertions": assertions,
    "review_support_groups": [
        "complete polar factor and exact infinitesimal Sylvester equation",
        "complete finite Haar-orbit analogue and mixed Sylvester equation",
        "all-entry convexity remainder, full weighted norms, signed-cap arithmetic",
    ],
    "additional_primary_scientific_groups": 0,
    "weighted_power_pairs": weights_checked,
    "scope": "complete auxiliary matrix algebra; no Wilson integral or all-mode analytic verification by a finite fixture",
    "proof_sha256": hashlib.sha256((HERE / "independent_polar_commutator_derivation.md").read_bytes()).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
(HERE / "independent_polar_algebra_check.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"status": "passed", "exact_assertions": assertions, "additional_primary_scientific_groups": 0}))
