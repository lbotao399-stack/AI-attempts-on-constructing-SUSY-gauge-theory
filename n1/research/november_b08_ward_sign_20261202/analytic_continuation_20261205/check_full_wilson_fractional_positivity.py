#!/usr/bin/env python3
"""Exact algebra for the full Wilson fractional-positivity/CAR note.

The external infinite-divisibility theorem is not inferred from these
finite checks.  No quadrature or interacting Ward-sign claim is made.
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
    return all(s.simplify(value) == 0 for value in matrix)


spin = s.Symbol("spin", nonnegative=True)
require(s.expand(1 + 4 * spin * (spin + 1) - (2 * spin + 1) ** 2) == 0,
        "exact_casimir_and_heat_clock")
require(1 + 4 * s.Rational(1, 2) * s.Rational(3, 2) == 4,
        "fundamental_bessel_index")
require(1 + 4 * s.Integer(1) * s.Integer(2) == 9,
        "adjoint_bessel_index")
require(2 + 3 == 5, "full_adjoint_log_increment")
require(4 * 2 == 8, "four_link_fundamental_log_increment")
require(s.Rational(1, 2) * s.Rational(1, 2) ** (-s.Rational(3, 2))
        == s.sqrt(2), "full_resolvent_integral")
require(s.Rational(7, 2) - 3 == s.Rational(1, 2),
        "full_six_hop_supremum_resolvent")
require(6 * s.Rational(1, 4) * 6 * 2 * 4 * 3 == 216,
        "all_six_hops_and_all_three_planes")
require(216 * 2 == 432, "complete_mass_frame_increment")
require(432 * 5 == 2160, "complete_mass_frame_log_bound")
require(4 * 4 * s.Rational(1, 2) == 8,
        "all_four_clover_leaves")
require(8 * 3 * 2 == 48, "complete_curvature_increment")
require(48 * 8 == 384, "complete_curvature_log_bound")
require(s.expand(2 * (s.sqrt(384) + s.sqrt(2160)) ** 2)
        == 5088 + 1152 * s.sqrt(10), "full_car_commutator_square")
require(s.Rational(13, 4) ** 2 > 10, "rational_root_upper_bound")
require(5088 + 1152 * s.Rational(13, 4) == 8832,
        "exact_rational_commutator_majorant")
require(8832 < 96 ** 2 and 96 ** 2 == 9216,
        "stated_full_product_commutator")

# Complete quaternion matrix: the leaf inequality loses exactly the
# nonnegative scalar-coordinate square, not an uncomputed color term.
q = s.symbols("q0:4", real=True)
r = s.symbols("r0:4", real=True)
sigma = (s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]),
         s.Matrix([[1, 0], [0, -1]]))
quaternion_difference = ((r[0] - q[0]) * s.eye(2)
                         + s.I * sum(((r[k + 1] - q[k + 1]) * sigma[k]
                                      for k in range(3)), s.zeros(2)))
chord = sum((r[k] - q[k]) ** 2 for k in range(4))
require(zero(quaternion_difference.H * quaternion_difference
             - chord * s.eye(2)), "full_quaternion_chord_identity")
leaf_difference = [-s.trace((-s.I * sigma[k] / 2)
                            * quaternion_difference) / 2
                   for k in range(3)]
require(s.expand(chord / 4 - sum(s.conjugate(x) * x for x in leaf_difference)
                 - (r[0] - q[0]) ** 2 / 4) == 0,
        "complete_three_color_leaf_inequality")
require(s.expand((sum(q[k] ** 2 for k in range(4))
                   + sum(r[k] ** 2 for k in range(4))
                   - 2 * sum(q[k] * r[k] for k in range(4))) - chord) == 0,
        "exact_transition_chord_expectation")


def annihilator(mode):
    result = s.MutableSparseMatrix(64, 64, {})
    for occupation in range(64):
        if occupation & (1 << mode):
            sign = (-1) ** ((occupation & ((1 << mode) - 1)).bit_count())
            result[occupation ^ (1 << mode), occupation] = sign
    return result


annihilators = [annihilator(mode) for mode in range(6)]
identity = s.eye(64)
for first in range(6):
    for second in range(6):
        require(zero(annihilators[first] * annihilators[second].T
                     + annihilators[second].T * annihilators[first]
                     - (identity if first == second else s.zeros(64))),
                "all_full_fock_canonical_anticommutators")

epsilon = s.Matrix([[0, 1], [-1, 0]])
coefficients_before = (s.Matrix([s.Rational(1, 2), s.Rational(-2, 3),
                                s.Rational(3, 5)]),
                       s.Matrix([s.Rational(4, 7), s.Rational(1, 3),
                                 s.Rational(-1, 4)]),
                       s.Matrix([s.Rational(-3, 8), s.Rational(5, 9),
                                 s.Rational(7, 10)]))
coefficients_after = (s.Matrix([s.Rational(2, 5), s.Rational(3, 4),
                               s.Rational(-1, 6)]),
                      s.Matrix([s.Rational(-1, 2), s.Rational(5, 8),
                                s.Rational(2, 3)]),
                      s.Matrix([s.Rational(3, 7), s.Rational(-4, 9),
                                s.Rational(1, 5)]))


def full_magnetic_row(coefficients):
    outputs = [s.zeros(64) for _ in range(4)]
    for plane in range(3):
        matrix = s.I * sigma[plane]
        creator_matrix = matrix * epsilon
        for output in range(2):
            for color in range(3):
                for spinor in range(2):
                    mode = 2 * color + spinor
                    outputs[2 + output] += (matrix[output, spinor]
                                             * coefficients[plane][color]
                                             * annihilators[mode])
                    outputs[output] += (creator_matrix[output, spinor]
                                         * coefficients[plane][color]
                                         * annihilators[mode].T)
    return outputs


before = full_magnetic_row(coefficients_before)
after = full_magnetic_row(coefficients_after)
difference = [after[a] - before[a] for a in range(4)]
coefficient_difference = [coefficients_after[p] - coefficients_before[p]
                          for p in range(3)]
direct_difference = full_magnetic_row(coefficient_difference)
for output in range(4):
    require(zero(difference[output] - direct_difference[output]),
            "complete_four_output_coefficient_difference")
for outputs, coefficients in ((before, coefficients_before),
                               (after, coefficients_after),
                               (difference, coefficient_difference)):
    scalar = 2 * sum((v.T * v)[0] for v in coefficients)
    require(zero(sum((entry.H * entry for entry in outputs), s.zeros(64))
                 - scalar * identity), "complete_original_car_square")
    require(zero(sum((entry * entry.H for entry in outputs), s.zeros(64))
                 - scalar * identity), "complete_reversed_car_square")
    for output in range(4):
        require(outputs[output].shape == (64, 64),
                "entire_fock_space_and_all_outputs_retained")

# Retaining only the annihilator spinor block would lose the scalar CAR
# identity: the actual four-output proof cannot be replaced by that block.
only_annihilators = sum((difference[a].H * difference[a]
                        for a in (2, 3)), s.zeros(64))
require(not zero(only_annihilators
                 - 2 * sum((v.T * v)[0] for v in coefficient_difference)
                 * identity), "dropped_creator_block_rejected")

print(json.dumps({
    "status": "passed",
    "total_exact_assertions": sum(counts.values()),
    "groups": dict(sorted(counts.items())),
    "scope": "exact clock, quaternion, six-hop, full 64-state four-output "
             "CAR and coefficient identities; infinite divisibility is the "
             "corrected cited primary theorem; no interacting gauge integral",
}, indent=2))
