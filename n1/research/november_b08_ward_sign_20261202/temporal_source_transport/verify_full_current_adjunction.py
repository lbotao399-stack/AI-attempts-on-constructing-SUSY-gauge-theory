#!/usr/bin/env python3
"""Exact full six-mode source-adjunction and ordered-coefficient checks.

The finite CAR calculation tests the algebra used by the all-dimensional
proof. It is not a lattice-volume or gauge-representation cutoff and does
not evaluate an interacting Ward numerator.
"""

import hashlib
import itertools
import json
from pathlib import Path

import sympy as s


counts = {}


def equal(category, left, right):
    difference = left - right
    assert all(s.expand(value) == 0 for value in difference), category
    counts[category] = counts.get(category, 0) + 1


def annihilator(mode):
    out = s.SparseMatrix(64, 64, {})
    for state in range(64):
        if state & (1 << mode):
            out[state ^ (1 << mode), state] = (-1) ** (
                state & ((1 << mode) - 1)
            ).bit_count()
    return out


operators = [annihilator(mode) for mode in range(6)]
identity = s.SparseMatrix(s.eye(64))
zero = s.SparseMatrix(64, 64, {})
for left, right in itertools.product(range(6), repeat=2):
    equal("complete_car_annihilation", operators[left] * operators[right]
          + operators[right] * operators[left], zero)
    equal("complete_car_contact", operators[left] * operators[right].H
          + operators[right].H * operators[left], identity if left == right else zero)


def pairing(matrix):
    out = s.SparseMatrix(64, 64, {})
    for left in range(6):
        for right in range(left + 1, 6):
            out += matrix[left, right] * operators[left] * operators[right]
    return out


def number(matrix):
    out = s.SparseMatrix(64, 64, {})
    for left, right in itertools.product(range(6), repeat=2):
        out += matrix[left, right] * operators[left].H * operators[right]
    return out


# All six original canonical positions participate in nonreal pairing.
# The full Gaussian density is E det(B) Gamma(B^-1) E^dagger.
matrix = s.diag(2, 3, 5, 7, 11, 13)
matrix_derivative = s.Matrix([
    [1, 2, 0, 0, 0, 1],
    [2, -1, 1, 0, 0, 0],
    [0, 1, 2, 3, 0, 0],
    [0, 0, 3, -2, 1, 0],
    [0, 0, 0, 1, 3, 2],
    [1, 0, 0, 0, 2, -3],
])
assert matrix * matrix_derivative != matrix_derivative * matrix
counts["noncommuting_number_tangent"] = 1
pairing_matrix = s.zeros(6)
pairing_derivative = s.zeros(6)
for left in range(6):
    for right in range(left + 1, 6):
        pairing_matrix[left, right] = (left + 1) + s.I * (right - left)
        pairing_matrix[right, left] = -pairing_matrix[left, right]
        pairing_derivative[left, right] = (right + 1) - s.I * (left + 1)
        pairing_derivative[right, left] = -pairing_derivative[left, right]

pair_operator = pairing(pairing_matrix)
pair_operator_derivative = pairing(pairing_derivative)
equal("full_pairing_nilpotency", pair_operator ** 4, zero)
equal("full_pairing_tangent_commutation",
      pair_operator * pair_operator_derivative,
      pair_operator_derivative * pair_operator)
factor = identity - pair_operator + pair_operator ** 2 / 2 - pair_operator ** 3 / 6
factor = factor.applyfunc(s.expand)
factor_derivative = (-factor * pair_operator_derivative).applyfunc(s.expand)
complementary_density = s.SparseMatrix(s.diag(*[
    s.prod(matrix[mode, mode] for mode in range(6) if not state & (1 << mode))
    for state in range(64)
]))
complementary_derivative = (
    s.trace(matrix.inv() * matrix_derivative) * complementary_density
    - complementary_density * number(matrix_derivative * matrix.inv())
)
equal("complete_number_density_tangent",
      complementary_derivative.H, complementary_derivative)
density = (factor * complementary_density * factor.H).applyfunc(s.expand)
density_derivative = (
    factor_derivative * complementary_density * factor.H
    + factor * complementary_derivative * factor.H
    + factor * complementary_density * factor_derivative.H
).applyfunc(s.expand)
print("Constructed the full 64-state density and its complete derivative.", flush=True)
equal("complete_density_adjoint", density.H, density)
equal("complete_density_derivative_adjoint", density_derivative.H, density_derivative)

pauli = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]),
         s.diag(1, -1)]
epsilon = s.Matrix([[0, 1], [-1, 0]])
gamma_zero = s.BlockMatrix([[s.zeros(2), s.eye(2)],
                            [s.eye(2), s.zeros(2)]]).as_explicit()
gamma = [s.BlockMatrix([[s.zeros(2), -s.I * sigma],
                        [s.I * sigma, s.zeros(2)]]).as_explicit()
         for sigma in pauli]
charge_conjugation = gamma[1] * gamma_zero
row_adjoint = -charge_conjugation * gamma_zero
equal("four_spinor_unitarity", row_adjoint.H * row_adjoint, s.eye(4))
equal("four_spinor_reality", row_adjoint.conjugate(), row_adjoint)
for matrix_gamma in gamma:
    electric_clifford = gamma_zero * matrix_gamma
    equal("electric_clifford_adjunction",
          -electric_clifford.conjugate() * row_adjoint,
          row_adjoint * electric_clifford)
for left, right in itertools.combinations(range(3), 2):
    magnetic_clifford = gamma[left] * gamma[right]
    equal("magnetic_clifford_adjunction",
          magnetic_clifford.conjugate() * row_adjoint,
          row_adjoint * magnetic_clifford)


def apply_rows(coefficients, rows):
    return [sum((coefficients[left, right] * rows[right] for right in range(4)), zero)
            for left in range(4)]


def coherent_rows(complete_density, color):
    two_operators = operators[2 * color: 2 * color + 2]
    top = [sum((epsilon[left, right] * complete_density * two_operators[right].H
                for right in range(2)), zero) for left in range(2)]
    return top + [operator * complete_density for operator in two_operators]


for color in range(3):
    rows = coherent_rows(density, color)
    row_derivatives = coherent_rows(density_derivative, color)
    for left, right in zip([row.H for row in rows], apply_rows(row_adjoint, rows)):
        equal("complete_majorana_row_adjunction", left, right)
    for left, right in zip([row.H for row in row_derivatives],
                           apply_rows(row_adjoint, row_derivatives)):
        equal("differentiated_majorana_row_adjunction", left, right)
    # Nonzero scalar potential and its logarithmic derivative are retained.
    weighted_rows = [3 * row for row in rows]
    weighted_derivatives = [21 * row + 3 * derivative
                            for row, derivative in zip(rows, row_derivatives)]
    for direction in range(3):
        electric = apply_rows(gamma_zero * gamma[direction], weighted_rows)
        electric_derivative = apply_rows(gamma_zero * gamma[direction], weighted_derivatives)
        # Adjoint of 2 Q D + Q' is -2 Q^dagger D - (Q')^dagger.
        for left, right in zip([-2 * row.H for row in electric],
                               apply_rows(row_adjoint, [2 * row for row in electric])):
            equal("complete_electric_derivative_coefficient", left, right)
        for left, right in zip([-row.H for row in electric_derivative],
                               apply_rows(row_adjoint, electric_derivative)):
            equal("complete_electric_multiplication_coefficient", left, right)
    for left_direction, right_direction in itertools.combinations(range(3), 2):
        magnetic = apply_rows(gamma[left_direction] * gamma[right_direction], weighted_rows)
        for left, right in zip([row.H for row in magnetic], apply_rows(row_adjoint, magnetic)):
            equal("complete_magnetic_adjunction", left, right)
print("Verified all four-spinor electric and magnetic source adjunctions.", flush=True)


products = {}
for length in range(4):
    for modes in itertools.combinations(range(6), length):
        product = identity
        for mode in modes:
            product = product * operators[mode]
        products[modes] = product

# Every independent degree-three coefficient of the twelve coherent
# variables is checked. Coincident annihilation/creation positions are
# included; products are formed through the full density before adjunction.
for left_length in range(4):
    for left_modes in itertools.combinations(range(6), left_length):
        for right_modes in itertools.combinations(range(6), 3 - left_length):
            reversal_sign = (-1) ** (
                left_length * (left_length - 1) // 2
                + (3 - left_length) * (2 - left_length) // 2
            )
            # products[right].H has reversed creator order, so undo that
            # reversal to recover the source theorem's specified order.
            left_sign = (-1) ** (left_length * (left_length - 1) // 2)
            right_sign = (-1) ** ((3 - left_length) * (2 - left_length) // 2)
            coefficient = right_sign * products[left_modes] * density * products[right_modes].H
            reversed_coefficient = left_sign * products[right_modes] * density * products[left_modes].H
            equal("all_ordered_cubic_coefficients", coefficient.H,
                  reversal_sign * reversed_coefficient)
            coefficient_derivative = right_sign * products[left_modes] * density_derivative * products[right_modes].H
            reversed_derivative = left_sign * products[right_modes] * density_derivative * products[left_modes].H
            equal("all_differentiated_ordered_cubic_coefficients", coefficient_derivative.H,
                  reversal_sign * reversed_derivative)

assert counts["all_ordered_cubic_coefficients"] == 220
assert counts["all_differentiated_ordered_cubic_coefficients"] == 220
report = {
    "result": "PASS",
    "checks": counts,
    "total_exact_identities": sum(counts.values()),
    "canonical_modes": 6,
    "retained_fock_states": 64,
    "retained_spinor_outputs": 4,
    "arithmetic": "exact Gaussian rational arithmetic in SymPy",
    "scope": "Complete finite CAR source adjunction and ordered coefficients; not a physical gauge-integral or score calculation.",
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "sympy_version": s.__version__,
}
Path(__file__).with_name("complete_current_adjunction_execution_receipt.json").write_text(
    json.dumps(report, indent=2) + "\n"
)
print(json.dumps(report, indent=2))
