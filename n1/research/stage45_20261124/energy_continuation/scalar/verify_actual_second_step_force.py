#!/usr/bin/env python3
"""Exact finite scalar check; no floating-point or physical field truncation.

The full-link identification of the axial classical test is the pinned
PR71 theorem. This program independently compares its quartic formula with
the original three-angle/81-path kernel moments and solves all 24 scalar
history coordinates through the cubic mean response.
"""

import json
from pathlib import Path

import sympy as s


def difference(size):
    matrix = s.zeros(size)
    for index in range(size):
        matrix[index, index] = -1
        matrix[index, (index + 1) % size] = 1
    return matrix


def block_sum(size):
    assert size % 3 == 0
    matrix = s.zeros(size // 3, size)
    for index in range(size):
        matrix[index // 3, index] = 1
    return matrix


def kernel_quartic(angles):
    # Each of these three angles occurs in 27 of the original 81 paths.
    first = sum(angles) / 3
    second = sum(angle**2 for angle in angles) / 3
    third = sum(angle**3 for angle in angles) / 3
    return -first * third / 24 + first**2 * second / 16 - first**4 / 32


def physical_filtered_quartic(profile):
    size = len(profile)
    derivative = difference(size)
    curvature_filter = (
        s.eye(size) + s.Rational(23, 27) * derivative.T * derivative
    ).inv()
    filtered = curvature_filter * derivative * profile
    value = 0
    for index in range(size):
        previous = filtered[(index - 1) % size]
        current = filtered[index]
        value += (
            -44177 * (previous**4 + current**4)
            + 158024 * (previous**3 * current + previous * current**3)
            - 228180 * previous**2 * current**2
        ) / 3779136
    return value


def strings(matrix):
    return [[str(s.factor(value)) for value in row] for row in matrix.tolist()]


def assert_zero(expression):
    assert s.expand(expression) == 0


def main():
    profile = s.Matrix(s.symbols("y0:6"))
    derivative = difference(6)
    curvature_filter = (
        s.eye(6) + s.Rational(23, 27) * derivative.T * derivative
    ).inv()
    flux = derivative * profile
    filtered = curvature_filter * flux
    reference_quartic = sum(
        -flux[index] ** 3 * filtered[index] / 24 + flux[index] ** 4 / 32
        for index in range(6)
    )
    physical_quartic = physical_filtered_quartic(profile)

    # Independent first-step elimination on all 18 scalar history entries.
    incoming_derivative = difference(18)
    incoming_block = block_sum(18)
    incoming_hessian = (
        27 * incoming_derivative.T * incoming_derivative
        + incoming_block.T * incoming_block
    )
    incoming_linear = incoming_hessian.inv() * incoming_block.T * profile
    incoming_flux = incoming_derivative * incoming_linear
    direct_physical_quartic = -27 * sum(value**4 for value in incoming_flux) / 96
    for index in range(6):
        direct_physical_quartic += kernel_quartic(
            [
                3 * incoming_linear[3 * index + offset] - profile[index]
                for offset in range(3)
            ]
        )
    comparison = s.Poly(
        s.expand(physical_quartic - direct_physical_quartic), *profile
    )
    assert comparison.is_zero
    for value in (
        incoming_hessian * incoming_linear - incoming_block.T * profile
    ):
        assert_zero(value)

    # Exact second-step free mean and complete six-variable compensation.
    terminal = s.Matrix([1, -1])
    outer_block = block_sum(6)
    hessian = (
        27 * derivative.T * curvature_filter * derivative
        + outer_block.T * outer_block
    )
    linear = hessian.inv() * outer_block.T * terminal
    assert linear == s.Matrix([173, 227, 173, -173, -227, -173]) / 3489
    substitution = dict(zip(profile, linear))
    compensation = s.Poly(
        s.expand(27 * (reference_quartic - physical_quartic)), *profile
    )
    force = s.Matrix(
        [
            s.factor(s.diff(compensation.as_expr(), coordinate).subs(substitution))
            for coordinate in profile
        ]
    )
    local_hessian = s.hessian(compensation.as_expr(), profile).subs(substitution)
    local_hessian = local_hessian.applyfunc(s.factor)
    mean_difference = (-hessian.inv() * force).applyfunc(s.factor)
    expected_force = s.Matrix(
        [6636088642, -1007417916, 6636088642,
         -6636088642, 1007417916, -6636088642]
    ) / 4679787297325
    expected_difference = s.Matrix(
        [-246035400236, -14529751976, -246035400236,
         246035400236, 14529751976, 246035400236]
    ) / 4000991621777307
    assert force == expected_force
    assert mean_difference == expected_difference
    assert local_hessian * linear == 3 * force
    assert local_hessian == local_hessian.T
    assert (hessian * mean_difference + force) == s.zeros(6, 1)
    principal_minors = [s.factor(hessian[:n, :n].det()) for n in range(1, 7)]
    assert all(value > 0 for value in principal_minors)

    outer_quartic = sum(
        kernel_quartic(
            [
                3 * profile[3 * index + offset] - terminal[index]
                for offset in range(3)
            ]
        )
        for index in range(2)
    )
    physical_force = s.Matrix(
        [
            s.diff(27 * physical_quartic + outer_quartic, coordinate)
            .subs(substitution)
            .cancel()
            for coordinate in profile
        ]
    )
    reference_force = s.Matrix(
        [
            s.diff(27 * reference_quartic + outer_quartic, coordinate)
            .subs(substitution)
            .cancel()
            for coordinate in profile
        ]
    )
    physical_cubic = (-hessian.inv() * physical_force).applyfunc(s.factor)
    reference_cubic = (-hessian.inv() * reference_force).applyfunc(s.factor)
    assert reference_cubic - physical_cubic == mean_difference

    # Independent simultaneous 24-coordinate physical history solve.
    full_hessian = s.zeros(24)
    full_hessian[:18, :18] = (
        27**2 * incoming_derivative.T * incoming_derivative
        + 27 * incoming_block.T * incoming_block
    )
    full_hessian[:18, 18:] = -27 * incoming_block.T
    full_hessian[18:, :18] = -27 * incoming_block
    full_hessian[18:, 18:] = 27 * s.eye(6) + outer_block.T * outer_block
    full_force_linear = s.zeros(24, 1)
    full_force_linear[18:, :] = outer_block.T * terminal
    full_linear = full_hessian.inv() * full_force_linear
    assert full_linear[18:, :] == linear
    assert full_linear[:18, :] == incoming_linear.subs(substitution)

    all_coordinates = s.Matrix(s.symbols("u0:24"))
    finest = all_coordinates[:18, :]
    middle = all_coordinates[18:, :]
    all_flux = incoming_derivative * finest
    full_quartic = -27**2 * sum(value**4 for value in all_flux) / 96
    full_quartic += 27 * sum(
        kernel_quartic(
            [3 * finest[3 * index + offset] - middle[index] for offset in range(3)]
        )
        for index in range(6)
    )
    full_quartic += sum(
        kernel_quartic(
            [3 * middle[3 * index + offset] - terminal[index] for offset in range(3)]
        )
        for index in range(2)
    )
    full_substitution = dict(zip(all_coordinates, full_linear))
    full_force_cubic = s.Matrix(
        [
            s.diff(full_quartic, coordinate).subs(full_substitution).cancel()
            for coordinate in all_coordinates
        ]
    )
    full_cubic = (-full_hessian.inv() * full_force_cubic).applyfunc(s.factor)
    assert full_hessian * full_cubic + full_force_cubic == s.zeros(24, 1)
    assert full_cubic[18:, :] == physical_cubic

    value = s.factor(compensation.as_expr().subs(substitution))
    force_cost = s.factor((force.T * hessian.inv() * force)[0] / 2)
    assert value == s.Rational(347462656, 5488328699283)
    assert force_cost == s.Rational(
        3250787917616428637008, 18723789768297192138546803775
    )
    certificate = {
        "status": "exact finite identities passed; no uniform physical closure",
        "canonical_input": "8316bf4e302d1e3c734f433907e174c983628666",
        "physical_axis_input": "ff9f764c10e2c1f52717f777ba68581081936e0e",
        "sympy_version": s.__version__,
        "first_step_independent_scalar_coordinates": 18,
        "second_step_simultaneous_scalar_coordinates": 24,
        "first_step_quartic_polynomial_identity": True,
        "all_linear_and_cubic_history_euler_residuals_zero": True,
        "normalization": "per terminal transverse site and period-two longitudinal cell",
        "second_step_linear_profile": strings(linear),
        "second_step_full_quadratic_hessian": strings(hessian),
        "positive_principal_minors": [str(value) for value in principal_minors],
        "compensation_quartic_monomials": [
            {"powers": list(powers), "coefficient": str(coefficient)}
            for powers, coefficient in compensation.terms()
        ],
        "compensation_quartic_value": str(value),
        "compensation_cubic_force": strings(force),
        "compensation_background_quadratic_hessian": strings(local_hessian),
        "reference_minus_physical_cubic_mean": strings(mean_difference),
        "physical_middle_cubic_profile": strings(physical_cubic),
        "reference_middle_cubic_profile": strings(reference_cubic),
        "simultaneous_physical_linear_history": strings(full_linear),
        "simultaneous_physical_cubic_history": strings(full_cubic),
        "half_force_inverse_hessian_force": str(force_cost),
    }
    target = Path(__file__).with_name("actual_second_step_force_certificate.json")
    target.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
    print("PASS: independent 18-coordinate quartic identity.")
    print("PASS: all 24 simultaneous physical history coordinates at orders one and three.")
    print("PASS: exact six-variable force, Hessian, and mean displacement.")
    print("Compensation quartic value:", value)
    print("Compensation cubic force:", list(force))
    print("Reference minus physical cubic mean:", list(mean_difference))
    print("Certificate:", target.name)


if __name__ == "__main__":
    main()
