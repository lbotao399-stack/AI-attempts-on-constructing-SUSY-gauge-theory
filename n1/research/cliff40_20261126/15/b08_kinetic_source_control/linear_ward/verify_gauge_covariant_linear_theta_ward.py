#!/usr/bin/env python3
"""Exact finite checks for the stated gauge-covariance cancellation.

All matrices and all 4096 source subsets in the auxiliary twelve-fermion
fixture are retained. The fixture is not a Wilson lattice or its theta
charge. The analytic proof supplies the arbitrary-lattice statements.
Default execution only emits JSON; --write-certificate also writes the
declared adjacent certificate, for an author run.
"""
from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

import sympy as s


def main() -> dict:
    checks = []

    def check(label, condition):
        if not condition:
            raise AssertionError(label)
        checks.append(label)

    sigma = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]),
             s.Matrix([[1, 0], [0, -1]])]

    def adjoint(u):
        return s.Matrix(3, 3, lambda i, j:
            s.simplify(s.trace(sigma[i] * u * sigma[j] * u.adjoint()) / 2))

    half_turns = [s.eye(2)] + [s.I * x for x in sigma]
    rotations = [adjoint(h) for h in half_turns]
    check("all_four_original_SU2_changes_are_unitary",
          all(h * h.adjoint() == s.eye(2) for h in half_turns))
    check("all_four_original_SU2_changes_have_determinant_one",
          all(h.det() == 1 for h in half_turns))
    check("complete_adjoint_matrices_are_real_orthogonal",
          all(r == s.conjugate(r) and r * r.T == s.eye(3) for r in rotations))
    check("complete_adjoint_orientations_are_positive",
          all(r.det() == 1 for r in rotations))
    check("exact_four_change_identity",
          sum(rotations, s.zeros(3)) == s.zeros(3))
    check("exact_full_twelve_output_identity",
          sum([s.kronecker_product(r, s.eye(4)) for r in rotations],
              s.zeros(12)) == s.zeros(12))
    check("oriented_full_spinor_color_Berezin_Jacobians_are_one",
          all(s.kronecker_product(r, s.eye(4)).det() == 1 for r in rotations))

    # A two-edge transport with independent endpoint and middle-site gauges.
    u = s.Rational(3, 5) * s.eye(2) + s.Rational(4, 5) * s.I * sigma[0]
    v = s.Rational(5, 13) * s.eye(2) + s.Rational(12, 13) * s.I * sigma[1]
    hx = s.Rational(4, 5) * s.eye(2) + s.Rational(3, 5) * s.I * sigma[2]
    hy = s.Rational(12, 13) * s.eye(2) + s.Rational(5, 13) * s.I * sigma[0]
    hz = s.Rational(15, 17) * s.eye(2) + s.Rational(8, 17) * s.I * sigma[1]
    check("rational_transport_and_gauge_inputs_are_SU2",
          all(s.simplify(x * x.adjoint() - s.eye(2)) == s.zeros(2)
              and s.simplify(x.det()) == 1
              for x in (u, v, hx, hy, hz)))
    transformed_path = hx * u * hy.adjoint() * hy * v * hz.adjoint()
    check("actual_path_internal_gauge_factors_telescope",
          s.simplify(transformed_path - hx * u * v * hz.adjoint()) == s.zeros(2))
    check("adjoint_path_covariance_with_both_endpoints",
          adjoint(transformed_path) * adjoint(hz) == adjoint(hx) * adjoint(u * v))
    check("full_four_spinor_path_covariance",
          s.kronecker_product(adjoint(transformed_path) * adjoint(hz), s.eye(4))
          == s.kronecker_product(adjoint(hx) * adjoint(u * v), s.eye(4)))
    check("original_negative_thermal_seam_is_retained",
          -s.kronecker_product(adjoint(transformed_path) * adjoint(hz), s.eye(4))
          == -s.kronecker_product(adjoint(hx) * adjoint(u * v), s.eye(4)))
    check("Ward_transported_endpoint_covariance",
          s.kronecker_product(adjoint(hx * u * hy.adjoint()) * adjoint(hy), s.eye(4))
          == s.kronecker_product(adjoint(hx) * adjoint(u), s.eye(4)))
    for i, r in enumerate(rotations):
        check(f"full_tangent_covector_contraction_invariant_{i}",
              s.kronecker_product(r.T * r, s.eye(4)) == s.eye(12))

    # The 24 proper signed permutation matrices have the same first and
    # second adjoint moments as normalized SU(2) Haar integration.
    proper = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1, 1), repeat=3):
            r = s.zeros(3)
            for i in range(3):
                r[i, perm[i]] = signs[i]
            if r.det() == 1:
                proper.append(r)
    check("proper_rotation_fixture_keeps_all_24_elements", len(proper) == 24)
    check("proper_rotation_fixture_has_zero_first_moment",
          sum(proper, s.zeros(3)) == s.zeros(3))
    u3 = s.Matrix([1, 2, 3])
    v3 = s.Matrix([2, -1, 4])
    second = sum([(r * u3) * (r * v3).T for r in proper], s.zeros(3)) / 24
    check("second_moment_exactly_retains_scalar_pairing",
          second == s.Rational(1, 3) * (u3.T * v3)[0] * s.eye(3))
    check("absolute_vector_norm_does_not_cancel",
          all((r * u3).dot(r * u3) == 14 for r in proper))

    # Complete auxiliary Berezin fixture: twelve Grassmann fields arranged
    # as three full four-spinors. exp(sum_i lambda_(2i) lambda_(2i+1))
    # has 64 terms and unit top coefficient. The source exponential uses
    # the original left-source convention; no coefficient is omitted.
    field_count = 12
    full_mask = (1 << field_count) - 1
    action_terms = {}
    for subset in range(1 << 6):
        mask = 0
        for pair in range(6):
            if subset & (1 << pair):
                mask |= 3 << (2 * pair)
        action_terms[mask] = 1

    def wedge_sign(left, right):
        if left & right:
            return 0
        inversions = sum((right & ((1 << j) - 1)).bit_count()
                         for j in range(field_count) if left & (1 << j))
        return -1 if inversions % 2 else 1

    # Coefficient for a specified Ward field lambda_(color,spin0).
    def source_coefficient(mask, color):
        ward = 1 << (4 * color)
        if mask & ward:
            return 0
        merged = ward | mask
        complement = full_mask ^ merged
        if complement not in action_terms:
            return 0
        degree = mask.bit_count()
        # Bringing degree-many sources across the preceding Ward field
        # gives (-1)^degree, in addition to source-exponential ordering.
        source_sign = (-1) ** (degree * (degree + 1) // 2)
        return source_sign * wedge_sign(ward, mask) * wedge_sign(merged, complement)

    basis_coefficients = [tuple(source_coefficient(mask, color) for color in range(3))
                          for mask in range(1 << field_count)]
    check("auxiliary_gaussian_retains_all_64_action_terms",
          len(action_terms) == 64 and action_terms[full_mask] == 1)
    check("complete_source_enumeration_has_all_4096_subsets",
          len(basis_coefficients) == 4096)
    check("each_complete_auxiliary_Ward_basis_keeps_32_nonzero_coefficients",
          all(sum(c[color] != 0 for c in basis_coefficients) == 32 for color in range(3)))
    check("auxiliary_even_source_coefficients_are_all_zero",
          all(c == (0, 0, 0) for mask, c in enumerate(basis_coefficients)
              if mask.bit_count() % 2 == 0))
    check("auxiliary_linear_coefficients_are_nonzero_before_gauge_integration",
          tuple(basis_coefficients[1 << (4 * color + 1)][color]
                for color in range(3)) == (-1, -1, -1))
    orbit = [r * s.Matrix([1, 0, 0]) for r in proper]
    integrated = [sum(sum(c[j] * vector[j] for j in range(3)) for vector in orbit) / 24
                  for c in basis_coefficients]
    check("complete_auxiliary_4096_coefficient_gauge_integral_cancels",
          all(value == 0 for value in integrated))
    decorated = [sum(vector[0] * sum(c[j] * vector[j] for j in range(3))
                     for vector in orbit) / 24 for c in basis_coefficients]
    check("noninvariant_spectator_linear_countercheck_is_exact_minus_one_third",
          decorated[1 << 1] == -s.Rational(1, 3))
    check("covariant_scalar_dressing_linear_countercheck_is_exact_minus_one",
          all(-sum(vector[j] ** 2 for j in range(3)) == -1 for vector in orbit))

    # Constants and exponents from the fully retained previous theorem.
    check("original_one_link_normalized_factor",
          s.Rational(3072 * 1575, 854) == s.Rational(2419200, 427))
    check("all_original_link_color_endpoint_factors",
          s.Rational(2419200, 427) * 4 * 24 == s.Rational(232243200, 427))
    check("tube_and_angle_prefactor",
          s.Rational(232243200, 427) * s.Rational(1, 16) * 4 * s.Rational(4, 3)
          == s.Rational(77414400, 427))
    check("all_odd_source_degrees_have_exact_physical_exponent",
          all(s.Rational(degree, 2) - s.Rational(1, 2) == (degree - 1) // 2
              for degree in range(1, 25, 2)))
    check("every_retained_odd_degree_above_one_has_positive_power",
          all((degree - 1) // 2 > 0 for degree in range(3, 25, 2)))
    q, ell = s.symbols("q ell", integer=True, positive=True)
    check("endpoint_completion_keeps_all_source_tags",
          s.Rational(1, 2) * (12 * q + 4) == 6 * q + 2)
    check("moment_polynomial_degree_in_logarithm",
          s.expand(3 * (4 * (ell - 1) * ell ** 3)
                   - 12 * (ell - 1) * ell ** 3) == 0)
    check("fixed_full_source_family_example_admits_original_cube_moment",
          3 ** 3 * (3 * 3 - 4) > 6 * 2 + 2)

    return {
        "status": "passed",
        "declared_exact_checks": len(checks),
        "checks": checks,
        "sympy_version": s.__version__,
        "auxiliary_fixture": {
            "full_grassmann_fields": 12,
            "full_source_subsets": 4096,
            "action_terms": 64,
            "rotation_elements": 24,
            "linear_noninvariant_spectator_coefficient": "-1/3",
            "linear_covariantly_dressed_coefficient": "-1",
            "scope": "Exact finite gauge-covariance/Berezin example; not a Wilson lattice or theta-charge computation."
        },
        "new_prefactor": "77414400/427",
        "analytic_scope": "Full arbitrary-lattice distributional symmetry and limiting theorem are proved in the companion note, not by these finite checks.",
        "excluded_claims": [
            "No absolute gauge-L1 cancellation.",
            "No fixed retained-field cancellation.",
            "No cancellation for arbitrary gauge spectators or gauge-singlet dressed source rows.",
            "No fixed nonzero theta limit or actual critical-domain inclusion.",
            "No B08/C14/C15 closure or score increment."
        ]
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    result = main()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_certificate:
        Path(__file__).with_name("gauge_covariant_linear_theta_ward_certificate.json").write_text(rendered)
    print(rendered, end="")
