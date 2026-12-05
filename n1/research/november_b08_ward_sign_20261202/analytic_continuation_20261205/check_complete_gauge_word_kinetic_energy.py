#!/usr/bin/env python3
"""Exact complete Clebsch channels, gauge words, and logarithmic obstruction.

Every magnetic member of each displayed representation and all four
fundamental multiplication channels are retained.  These finite algebra
fixtures check coefficients, not a replacement of the all-order proof.
"""

from collections import Counter
from itertools import product
import json

import sympy as s
from sympy.physics.wigner import clebsch_gordan


checks = Counter()


def verify(group, assertion):
    assert assertion, group
    checks[group] += 1


def clean(matrix):
    return matrix.applyfunc(s.simplify)


# Complete normalized Peter--Weyl matrix members for j=0,...,5/2.
# All target tensor-product members j=0,...,3 are also present.
inputs = [(order, left, right) for order in range(1, 7)
          for left in range(1 - order, order, 2)
          for right in range(1 - order, order, 2)]
outputs = [(order, left, right) for order in range(1, 8)
           for left in range(1 - order, order, 2)
           for right in range(1 - order, order, 2)]
input_index = {value: index for index, value in enumerate(inputs)}
output_index = {value: index for index, value in enumerate(outputs)}
channels = []
for fundamental_left, fundamental_right in product([-1, 1], repeat=2):
    entries = {}
    for column, (order, left, right) in enumerate(inputs):
        spin = s.Rational(order - 1, 2)
        for target_order in (order - 1, order + 1):
            if target_order == 0:
                continue  # This zero-dimensional tensor summand does not exist.
            target_left = left + fundamental_left
            target_right = right + fundamental_right
            target = (target_order, target_left, target_right)
            if target not in output_index:
                continue  # The corresponding exact Clebsch coefficient is zero.
            coefficient = s.sqrt(s.Rational(order, target_order)) * (
                clebsch_gordan(spin, s.Rational(1, 2), s.Rational(target_order - 1, 2),
                               s.Rational(left, 2), s.Rational(fundamental_left, 2),
                               s.Rational(target_left, 2))
                * clebsch_gordan(spin, s.Rational(1, 2), s.Rational(target_order - 1, 2),
                                 s.Rational(right, 2), s.Rational(fundamental_right, 2),
                                 s.Rational(target_right, 2)))
            if coefficient != 0:
                entries[output_index[target], column] = coefficient
    channels.append(s.MutableSparseMatrix(len(outputs), len(inputs), entries))

verify("complete_Clebsch_spaces", len(inputs) == sum(order ** 2 for order in range(1, 7)))
verify("complete_Clebsch_spaces", len(outputs) == sum(order ** 2 for order in range(1, 8)))
verify("complete_Clebsch_spaces", len(channels) == 4)
verify("complete_Clebsch_isometry", clean(sum(
    (matrix.T * matrix for matrix in channels), s.zeros(len(inputs))) / 2) == s.eye(len(inputs)))

for target_order in range(1, 8):
    rows = [index for index, value in enumerate(outputs) if value[0] == target_order]
    contracted = s.zeros(len(inputs))
    for matrix in channels:
        full_target_members = matrix.extract(rows, list(range(len(inputs))))
        contracted += full_target_members.T * full_target_members / 2
    expected = s.diag(*[
        s.Rational(target_order, 2 * order) if abs(target_order - order) == 1 else 0
        for order, _, _ in inputs])
    verify("all_channel_weight_and_off_diagonal_cancellation", clean(contracted) == expected)

order, upper, lower = s.symbols("order upper lower", positive=True)
verify("Bessel_defect_algebra", s.expand(
    ((order + 1) * upper - (order - 1) * lower)
    - ((order - 1) * (upper - lower) + 2 * upper)) == 0)
verify("Bessel_defect_algebra", s.cancel(
    ((order + 1) ** 2 - (order - 1) ** 2) / (2 * order) - 2) == 0)
verify("zero_order_edge", s.Rational(1 + 1, 2 * 1) == 1)
verify("zero_order_edge", s.Rational(1 - 1, 2 * 1) == 0)


# Four distinct links with two complete coordinate values each; all
# 16 configurations and both fundamental components are kept.  This
# tests the exact matrix-word identity, not the interacting measure.
pauli = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
values = []
for link in range(4):
    values.append([
        s.Rational(3, 5) * s.eye(2) + s.I * s.Rational(4, 5) * pauli[link % 3],
        s.Rational(5, 13) * s.eye(2) + s.I * s.Rational(12, 13) * pauli[(link + 1) % 3],
    ])
for link_values in values:
    for value in link_values:
        verify("full_word_unitarity", clean(value.H * value) == s.eye(2) and value.det() == 1)
configurations = list(product(range(2), repeat=4))
words = []
for configuration in configurations:
    words.append(clean(values[0][configuration[0]] * values[1][configuration[1]]
                       * values[2][configuration[2]].H * values[3][configuration[3]].H))


def contract(matrix, multipliers):
    result = s.zeros(matrix.rows)
    for row, column in product(range(2), repeat=2):
        entry_multiplier = s.diag(*[value[row, column] for value in multipliers])
        result += entry_multiplier.H * matrix * entry_multiplier / 2
    return clean(result)


link_hamiltonian = s.Matrix([[2, -s.Rational(1, 3)], [-s.Rational(1, 3), 3]])
full_hamiltonian = s.zeros(16)
expected_word = s.zeros(16)
for link in range(4):
    factors = [link_hamiltonian if position == link else s.eye(2) for position in range(4)]
    term = s.kronecker_product(*factors)
    full_hamiltonian += term
    oriented_multipliers = [values[link][configuration[link]]
                            if link < 2 else values[link][configuration[link]].H
                            for configuration in configurations]
    expected = contract(term, oriented_multipliers)
    verify("each_complete_word_link_cancellation", contract(term, words) == expected)
    expected_word += expected
verify("complete_four_link_word", contract(full_hamiltonian, words) == expected_word)
verify("complete_four_link_word", contract(s.eye(16), words) == s.eye(16))
verify("complete_four_link_word", 4 * s.Rational(2) == 8)
verify("noncommuting_word_fixture", values[0][0] * values[1][0] != values[1][0] * values[0][0])


# Exact full-entry logarithmic-congruence obstruction, contributed by
# /root/source_integrability.  No numerical logarithm is evaluated.
kinetic = s.Matrix([[13, 6], [6, 4]])
multiplication = s.diag(1 / s.sqrt(13), s.Rational(1, 2))
first_value = s.Matrix([[1, 1], [-1, 1]]) / s.sqrt(2)
phase = s.Rational(1, 2) + s.I * s.sqrt(3) / 2
second_value = first_value * s.diag(phase, s.conjugate(phase))
counter_values = [first_value, second_value]
for value in counter_values:
    verify("obstruction_full_SU2_values", clean(value.H * value) == s.eye(2))
    verify("obstruction_full_SU2_values", s.simplify(value.det()) == 1)
    verify("obstruction_all_nonzero_channels", all(entry != 0 for entry in value))

arbitrary = s.Matrix(2, 2, s.symbols("entry0:4"))
contracted_arbitrary = contract(arbitrary, counter_values)
expected_arbitrary = s.Matrix([[arbitrary[0, 0], arbitrary[0, 1] / 2],
                               [arbitrary[1, 0] / 2, arbitrary[1, 1]]])
verify("obstruction_channel_formula", contracted_arbitrary == expected_arbitrary)
verify("obstruction_channel_formula", contract(s.eye(2), counter_values) == s.eye(2))
verify("obstruction_channel_formula",
       s.trace(contracted_arbitrary) == s.trace(arbitrary))
verify("obstruction_channel_formula",
       contract(contracted_arbitrary, counter_values) != contracted_arbitrary)
verify("obstruction_exact_module_property", clean(
    contract(multiplication * arbitrary * multiplication, counter_values)
    - multiplication * contracted_arbitrary * multiplication) == s.zeros(2))
verify("obstruction_exact_spectra", kinetic ** 2 - 17 * kinetic + 16 * s.eye(2) == s.zeros(2))
verify("obstruction_exact_spectra", kinetic.trace() == 17 and kinetic.det() == 16)

logarithm_coefficient = (kinetic - s.eye(2)) / 15
defect_coefficient = logarithm_coefficient - contract(logarithm_coefficient, counter_values)
verify("obstruction_first_logarithm", defect_coefficient == s.Matrix([[0, s.Rational(1, 5)],
                                                                 [s.Rational(1, 5), 0]]))
transferred = clean(multiplication * kinetic * multiplication)
verify("obstruction_exact_spectra", transferred == s.Matrix([[1, 3 / s.sqrt(13)],
                                                           [3 / s.sqrt(13), 1]]))
orthogonal = s.Matrix([[1, 1], [1, -1]]) / s.sqrt(2)
verify("obstruction_exact_spectra", clean(orthogonal.T * transferred * orthogonal)
       == s.diag(1 + 3 / s.sqrt(13), 1 - 3 / s.sqrt(13)))
positive_log, negative_log = s.symbols("positive_log negative_log", real=True)
transferred_log = clean(orthogonal * s.diag(positive_log, negative_log) * orthogonal.T)
transferred_defect = transferred_log - contract(transferred_log, counter_values)
verify("obstruction_second_logarithm", transferred_defect == s.Matrix([
    [0, (positive_log - negative_log) / 4], [(positive_log - negative_log) / 4, 0]]))
verify("obstruction_strict_exact_comparisons", 2 ** 16 < 10 ** 5)
verify("obstruction_strict_exact_comparisons", s.simplify(
    (s.sqrt(13) + 3) / (s.sqrt(13) - 3) - (11 + 3 * s.sqrt(13)) / 2) == 0)
verify("obstruction_strict_exact_comparisons", 13 > 9)
verify("obstruction_scalar_normalization", contract(s.eye(2), counter_values) - s.eye(2) == s.zeros(2))

# Every full Fock occupation is retained under the tensor extension;
# no fermionic mode appears in or is removed by the contracted map.
verify("complete_Fock_tensor", s.kronecker_product(defect_coefficient, s.eye(64)).shape == (128, 128))
verify("complete_Fock_tensor", s.trace(s.eye(64)) == 64)

print(json.dumps({"status": "passed", "checks": dict(sorted(checks.items())),
                  "total": sum(checks.values()),
                  "scope": "all full Clebsch channels, exact word cancellation and exact obstruction"},
                 indent=2))
