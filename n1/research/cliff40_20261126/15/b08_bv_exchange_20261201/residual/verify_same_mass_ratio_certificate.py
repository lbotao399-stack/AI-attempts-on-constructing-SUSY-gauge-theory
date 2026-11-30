#!/usr/bin/env python3
"""Exact finite checks of the coupled same-mass certificate.

No physical transfer eigenvalues or Wilson integrals are evaluated.
The full-column examples test the Gram implication only.
"""
import json
from pathlib import Path
import sys

import sympy as sympy


def real_inner_product(left, right):
    return sympy.simplify(sympy.re((left.conjugate().T * right)[0]))


def polynomial_identities():
    current, weighted, gamma_mean, magnetic, ordinary, gamma, mass = sympy.symbols(
        "current weighted gamma_mean magnetic ordinary gamma mass", real=True
    )
    wronskian = ordinary * current + gamma * gamma_mean
    variance = current * weighted - gamma_mean ** 2
    determinant_direction_norm = (
        ordinary ** 2 * current
        + 2 * ordinary * gamma * gamma_mean
        + gamma ** 2 * weighted
    )
    numerator_direction_norm = current * variance
    direction_cross = -gamma * variance
    combined_norm = (
        (gamma_mean + mass * ordinary) ** 2 * current
        + 2 * (gamma_mean + mass * ordinary)
        * (mass * gamma - current) * gamma_mean
        + (mass * gamma - current) ** 2 * weighted
    )
    assert sympy.expand(
        combined_norm - numerator_direction_norm
        - 2 * mass * direction_cross
        - mass ** 2 * determinant_direction_norm
    ) == 0
    quadratic = (
        (wronskian ** 2 - magnetic * determinant_direction_norm) * mass ** 2
        + 2 * magnetic * gamma * variance * mass
        - magnetic * current * variance
    )
    assert sympy.expand(
        quadratic - (mass ** 2 * wronskian ** 2 - magnetic * combined_norm)
    ) == 0
    assert sympy.expand(
        current * determinant_direction_norm - gamma ** 2 * variance
        - wronskian ** 2
    ) == 0
    assert sympy.expand(
        sympy.discriminant(quadratic, mass)
        - 4 * wronskian ** 2 * magnetic * variance * (current - magnetic)
    ) == 0
    increment = sympy.symbols("increment", nonnegative=True)
    assert sympy.expand(
        quadratic.subs(weighted, weighted + increment) - quadratic
        + magnetic * increment * (current - gamma * mass) ** 2
    ) == 0
    return {
        "combined_full_column_norm": True,
        "whole_quadratic_second_moment_replacement": True,
        "retained_error_covariance": True,
        "exact_discriminant": True,
    }


def full_column_examples():
    imaginary = sympy.I
    gamma_zero = sympy.Matrix([
        [0, 0, 1, 0], [0, 0, 0, 1],
        [1, 0, 0, 0], [0, 1, 0, 0],
    ])
    assert gamma_zero.conjugate().T == gamma_zero
    assert gamma_zero ** 2 == sympy.eye(4)
    current_column = sympy.Matrix([1, 1 + imaginary, 2 - imaginary, -1])
    weighted_column = 2 * gamma_zero * current_column
    assert weighted_column != 2 * current_column
    assert weighted_column != -2 * current_column
    current = real_inner_product(current_column, current_column)
    weighted = real_inner_product(weighted_column, weighted_column)
    gamma_mean = real_inner_product(current_column, weighted_column)
    separation = sympy.Integer(12)
    ordinary = (weighted - current) * separation / 2 + 5
    gamma = sympy.Rational(1, 5)
    weighted_upper = current + 2 * ordinary / separation
    assert weighted_upper > weighted
    wronskian = ordinary * current + gamma * gamma_mean
    variance = current * weighted_upper - gamma_mean ** 2
    determinant_direction_norm_upper = (
        ordinary ** 2 * current + 2 * ordinary * gamma * gamma_mean
        + gamma ** 2 * weighted_upper
    )
    outcomes = []
    for sign in [-1, 1]:
        magnetic_column = sign * sympy.Matrix(
            [imaginary, 1, 1, 1 + imaginary]
        ) / 100
        electric_column = current_column - magnetic_column
        magnetic = real_inner_product(magnetic_column, magnetic_column)
        electric = real_inner_product(electric_column, electric_column)
        mixed = real_inner_product(electric_column, magnetic_column)
        ordinary_electric = real_inner_product(current_column, electric_column)
        weighted_electric = real_inner_product(weighted_column, electric_column)
        numerator = current * weighted_electric - gamma_mean * ordinary_electric
        determinant = gamma * weighted_electric + ordinary * ordinary_electric
        numerator_column = gamma_mean * current_column - current * weighted_column
        determinant_column = ordinary * current_column + gamma * weighted_column
        assert numerator == real_inner_product(numerator_column, magnetic_column)
        assert determinant == wronskian - real_inner_product(
            determinant_column, magnetic_column
        )
        assert (determinant - wronskian) ** 2 <= (
            magnetic * determinant_direction_norm_upper
        )
        assert numerator ** 2 <= variance * (electric * magnetic - mixed ** 2)
        denominator_margin = (
            wronskian ** 2 - magnetic * determinant_direction_norm_upper
        )
        assert denominator_margin > 0
        assert determinant > 0
        assert current > magnetic
        mass = numerator / determinant
        quadratic = (
            denominator_margin * mass ** 2
            + 2 * magnetic * gamma * variance * mass
            - magnetic * current * variance
        )
        combined_column = numerator_column + mass * determinant_column
        assert real_inner_product(combined_column, magnetic_column) == mass * wronskian
        exact_cauchy_difference = (
            mass ** 2 * wronskian ** 2
            - magnetic * real_inner_product(combined_column, combined_column)
        )
        assert exact_cauchy_difference <= 0
        assert sympy.simplify(
            quadratic - exact_cauchy_difference
            + magnetic * (weighted_upper - weighted) * (current - gamma * mass) ** 2
        ) == 0
        assert quadratic <= 0
        outcomes.append({
            "magnetic_sign": sign,
            "numerator_sign": int(sympy.sign(numerator)),
            "positive_same_mass_determinant": True,
            "coupled_quadratic": True,
            "electric_magnetic_gram_strict": bool(electric * magnetic - mixed ** 2 > 0),
        })
    assert {entry["numerator_sign"] for entry in outcomes} == {-1, 1}
    return outcomes


def main():
    report = {
        "status": "passed",
        "scope": "Finite algebra and full-column Gram checks; no physical Haar integral or spectral value evaluated.",
        "groups": {
            "coupled_polynomial_identities": polynomial_identities(),
            "full_four_spinor_error_columns": full_column_examples(),
        },
        "sympy_version": sympy.__version__,
        "new_completion_credit": "0",
    }
    output = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if len(sys.argv) == 3 and sys.argv[1] == "--output":
        Path(sys.argv[2]).write_text(output, encoding="utf-8")
    elif len(sys.argv) != 1:
        raise SystemExit("usage: verify_same_mass_ratio_certificate.py [--output PATH]")
    print(output, end="")


if __name__ == "__main__":
    main()
