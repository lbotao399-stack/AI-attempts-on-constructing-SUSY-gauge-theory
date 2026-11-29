#!/usr/bin/env python3
"""Exact color/order audit for the completed-source orbit calculation.

The payload matrices in this checker stand for entries AFTER the complete
Berezin integration.  The identities are polynomial identities for arbitrary
entries, so no Fock occupation, Dirac inverse, or physical spinor row is
selected.  This is not a finite lattice simulation.

The eight quaternion matrices match normalized SU(2) Haar first moments in
the fundamental and adjoint representations.  Same-copy contracted products
are conjugation-invariant.  These facts suffice for precisely the double-
orbit contractions checked here; no claim of general Haar quadrature is made.
"""

from __future__ import annotations

import json
from pathlib import Path
import platform

import sympy as sp


IDENTITY = sp.eye(2)
ZERO = sp.zeros(2)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.Matrix([[1, 0], [0, -1]]),
)
GENERATORS = tuple(-sp.I * matrix / 2 for matrix in PAULI)
QUATERNION = (IDENTITY, -IDENTITY) + tuple(
    sign * sp.I * matrix for matrix in PAULI for sign in (1, -1)
)


def reduced(matrix: sp.Matrix) -> sp.Matrix:
    return matrix.applyfunc(sp.expand)


def assert_matrix_equal(left: sp.Matrix, right: sp.Matrix) -> None:
    assert reduced(left - right) == ZERO


def trace(matrix: sp.Matrix) -> sp.Expr:
    return sp.expand(sp.trace(matrix))


def arbitrary_matrix(prefix: str) -> sp.Matrix:
    entries = sp.symbols(f"{prefix}_00 {prefix}_01 {prefix}_10 {prefix}_11")
    return sp.Matrix(2, 2, entries)


def arbitrary_traceless(prefix: str) -> sp.Matrix:
    diagonal, upper, lower = sp.symbols(f"{prefix}_diagonal {prefix}_upper {prefix}_lower")
    return sp.Matrix([[diagonal, upper], [lower, -diagonal]])


def rational_link(axis: int, scalar: int, vector: int, denominator: int) -> sp.Matrix:
    result = (scalar * IDENTITY + sp.I * vector * PAULI[axis]) / denominator
    assert_matrix_equal(result.conjugate().T * result, IDENTITY)
    assert sp.expand(result.det()) == 1
    return result


def adjoint_orbit_mean(matrix: sp.Matrix) -> sp.Matrix:
    return reduced(sum((rotation * matrix * rotation.conjugate().T
                        for rotation in QUATERNION), ZERO) / len(QUATERNION))


def ordered_transport_and_fundamental_covariance() -> dict:
    """Both literal errors, both link orientations, independent source orders."""
    link_x_past = rational_link(0, 3, 4, 5)
    link_y_past = rational_link(1, 5, 12, 13)
    past_spatial = rational_link(2, 8, 15, 17)
    link_x_future = rational_link(2, 3, 4, 5)
    link_y_future = rational_link(0, 5, 12, 13)
    future_spatial = rational_link(1, 8, 15, 17)
    middle_spatial = rational_link(1, 3, 4, 5) * rational_link(2, 5, 12, 13)

    preceding = reduced(link_x_past.conjugate().T * past_spatial * link_y_past)
    central = reduced(middle_spatial)
    following = reduced(link_x_future * future_spatial * link_y_future.conjugate().T)

    assert_matrix_equal(sum(QUATERNION, ZERO), ZERO)
    assert_matrix_equal(sum((rotation.conjugate().T for rotation in QUATERNION), ZERO), ZERO)

    # Trace cyclicity reduces the entire two-orbit contraction to this exact
    # numerical matrix moment.  It multiplies the FULL ordered payload.
    two_copy_trace_moment = reduced(sum(
        ((first.conjugate().T - second.conjugate().T) * (first - second)
         for first in QUATERNION for second in QUATERNION), ZERO)
        / (2 * len(QUATERNION) ** 2))
    assert_matrix_equal(two_copy_trace_moment, IDENTITY)

    covariance_checks = 0
    frame_checks = 0
    ordering_checks = 0
    for orientation in ("forward", "inverse"):
        if orientation == "forward":
            boundary_left, middle, boundary_right = preceding, central, following
        else:
            boundary_left = preceding.conjugate().T
            middle = central.conjugate().T
            boundary_right = following.conjugate().T

        for order in ("annihilator_before_density", "density_before_creator"):
            # Both orders have independent arbitrary coefficients; no identity
            # between their completed source integrals is assumed.
            coefficient = arbitrary_matrix(f"coefficient_{orientation}_{order}")
            completed_source = arbitrary_traceless(f"source_{orientation}_{order}")

            left_open = middle - boundary_left
            right_payload = coefficient * middle.conjugate().T * completed_source
            left_payload = completed_source * boundary_left * coefficient
            right_open = middle.conjugate().T - boundary_right.conjugate().T

            original_sum = trace(
                completed_source * (middle - boundary_left) * coefficient * middle.conjugate().T
                + completed_source * boundary_left * coefficient
                * (middle.conjugate().T - boundary_right.conjugate().T))
            ordered_open_sum = trace(left_open * right_payload + left_payload * right_open)
            assert sp.expand(original_sum - ordered_open_sum) == 0
            # The same signed grouping has both temporal plaquette transports
            # on their actual sides of the complete intervening payload.
            grouped = trace(completed_source * (
                middle * coefficient * middle.conjugate().T
                - (boundary_left * middle.conjugate().T)
                * (middle * coefficient * middle.conjugate().T)
                * (middle * boundary_right.conjugate().T)))
            assert sp.expand(original_sum - grouped) == 0
            ordering_checks += 2

            resampled = trace(two_copy_trace_moment * left_open * right_payload
                              + two_copy_trace_moment * left_payload * right_open)
            assert sp.expand(resampled - original_sum) == 0
            covariance_checks += 1

            for rotation in QUATERNION:
                inverse_rotation = rotation.conjugate().T
                if orientation == "forward":
                    # A central-vertex rotation changes the *target* of the
                    # previous temporal link and the *source* of the next.
                    transformed_preceding = (
                        (link_x_past * inverse_rotation).conjugate().T
                        * past_spatial * link_y_past)
                    transformed_middle = rotation * central
                    transformed_following = (rotation * link_x_future
                                              * future_spatial * link_y_future.conjugate().T)
                else:
                    # For an incoming spatial bond the marked source is its
                    # target.  Invert the full transformed original paths.
                    transformed_preceding = (
                        link_x_past.conjugate().T * past_spatial
                        * (link_y_past * inverse_rotation)).conjugate().T
                    transformed_middle = (central * inverse_rotation).conjugate().T
                    transformed_following = (
                        link_x_future * future_spatial
                        * (rotation * link_y_future).conjugate().T).conjugate().T
                assert_matrix_equal(transformed_preceding, rotation * boundary_left)
                assert_matrix_equal(transformed_middle, rotation * middle)
                assert_matrix_equal(transformed_following, rotation * boundary_right)
                frame_checks += 3

                # This is the covariance of the complete source AFTER the
                # full Berezin change of variables, not density invariance
                # at fixed, unrotated Grassmann coordinates.
                transformed_source = rotation * completed_source * inverse_rotation
                assert_matrix_equal(
                    coefficient * transformed_middle.conjugate().T * transformed_source,
                    right_payload * inverse_rotation)
                assert_matrix_equal(
                    transformed_source * transformed_preceding * coefficient,
                    rotation * left_payload)
                transformed_sum = trace(
                    transformed_source
                    * (transformed_middle - transformed_preceding)
                    * coefficient * transformed_middle.conjugate().T
                    + transformed_source * transformed_preceding * coefficient
                    * (transformed_middle.conjugate().T
                       - transformed_following.conjugate().T))
                assert sp.expand(transformed_sum - original_sum) == 0
                covariance_checks += 3

    return {
        "name": "actual_ordered_errors_and_fundamental_orbit_covariance",
        "status": "PASS",
        "original_common_frame_path_equalities": frame_checks,
        "full_payload_covariance_equalities": covariance_checks,
        "ordered_grouping_equalities": ordering_checks,
        "link_orientations": ["forward", "inverse"],
        "coherent_orders": ["annihilator_before_density", "density_before_creator"],
        "two_copy_trace_moment": "I_2 exactly",
        "connected_reconstruction_factor": "1",
        "payload_scope": "arbitrary completed Berezin source entries, not selected occupations",
    }


def magnetic_orbit_and_cross_casimirs() -> dict:
    """The contracted Casimirs, including the necessary Fierz distinction."""
    complete_matrix = arbitrary_matrix("complete_ordered_contraction")
    casimir_sum = sum((generator * generator for generator in GENERATORS), ZERO)
    assert_matrix_equal(casimir_sum, -sp.Rational(3, 4) * IDENTITY)

    uncontracted_cross = -sum((generator * complete_matrix * generator
                               for generator in GENERATORS), ZERO)
    assert_matrix_equal(uncontracted_cross,
                        sp.trace(complete_matrix) * IDENTITY / 2 - complete_matrix / 4)
    assert sp.expand(trace(uncontracted_cross)
                     - sp.Rational(3, 4) * trace(complete_matrix)) == 0
    # This guard prevents promoting the contracted statement to a false
    # matrix identity before the auxiliary color trace.
    assert reduced(uncontracted_cross - sp.Rational(3, 4) * complete_matrix) != ZERO

    magnetic_and_linked = arbitrary_traceless("whole_adjoint_coefficient")
    complete_dual_source = arbitrary_traceless("complete_dual_source")
    assert_matrix_equal(adjoint_orbit_mean(magnetic_and_linked), ZERO)
    assert_matrix_equal(adjoint_orbit_mean(complete_dual_source), ZERO)
    double_resampled = sp.Integer(0)
    for first in QUATERNION:
        for second in QUATERNION:
            coefficient_difference = (first * magnetic_and_linked * first.conjugate().T
                                      - second * magnetic_and_linked * second.conjugate().T)
            source_difference = (first * complete_dual_source * first.conjugate().T
                                 - second * complete_dual_source * second.conjugate().T)
            double_resampled += trace(coefficient_difference * source_difference)
    double_resampled = sp.expand(double_resampled / (2 * len(QUATERNION) ** 2))
    assert sp.expand(double_resampled - trace(magnetic_and_linked * complete_dual_source)) == 0

    adjoint_casimir = ZERO
    adjoint_cross = sp.Integer(0)
    for generator in GENERATORS:
        coefficient_derivative = generator * magnetic_and_linked - magnetic_and_linked * generator
        source_derivative = generator * complete_dual_source - complete_dual_source * generator
        adjoint_casimir += generator * coefficient_derivative - coefficient_derivative * generator
        adjoint_cross += trace(coefficient_derivative * source_derivative)
    assert_matrix_equal(adjoint_casimir, -2 * magnetic_and_linked)
    assert sp.expand(adjoint_cross - 2 * trace(magnetic_and_linked * complete_dual_source)) == 0
    assert sp.Rational(4, 3) * sp.Rational(3, 4) == 1
    assert sp.Rational(1, 2) * 2 == 1

    return {
        "name": "complete_adjoint_orbit_and_contracted_cross_casimirs",
        "status": "PASS",
        "fundamental_cross_casimir_after_color_trace": "3/4",
        "fundamental_inverse_casimir": "4/3",
        "uncontracted_fierz_identity": "(tr M) I_2/2 - M/4",
        "adjoint_casimir": "-2",
        "adjoint_cross_casimir_after_color_trace": "2",
        "adjoint_inverse_casimir": "1/2",
        "both_composed_orbit_factors": "1",
        "two_copy_adjoint_reconstruction_factor": "1",
        "false_uncontracted_casimir_promotion_detected": True,
    }


def main() -> None:
    groups = [ordered_transport_and_fundamental_covariance(),
              magnetic_orbit_and_cross_casimirs()]
    receipt = {
        "author": "ChatGPT, GPT-6 Astra Pro, /root/connected_current_estimate",
        "input_commit": "75d13e5d1a19dd5830762c0c648e2f8fa5a73e82",
        "exact_check_groups": len(groups),
        "groups": groups,
        "status": "PASS",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "physical_bound_proved": False,
        "physical_current_normalization_changed": False,
        "complete_payload_retained": True,
        "physical_N36_integral_executed": False,
        "score_ledger_modified": False,
        "proof_scope": "exact SU(2) color/order identities after complete Berezin integration",
        "finite_average_scope": "fundamental and adjoint first moments and invariant contracted products only",
        "force_residual_casimir_checks_counted_here": False,
    }
    receipt_path = Path(__file__).with_name("physical_orbit_covariance_checks.json")
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"PASS: {len(groups)} exact orbit/color/order check groups; no physical bound claimed.")


if __name__ == "__main__":
    main()
