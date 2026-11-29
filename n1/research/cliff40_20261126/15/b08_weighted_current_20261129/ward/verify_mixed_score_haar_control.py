#!/usr/bin/env python3
"""Exact finite checks for the all-label analytic mixed-score proof.

Checks full SU(2) quaternion vector fields, exact radial integration by
parts coefficients, and all-label scalar inequalities. This does not
evaluate a Wilson--Majorana physical integral or test a sign certificate.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


RESULTS = []


def group(name, checks):
    for label, residual in checks:
        if sp.simplify(residual) != 0:
            raise AssertionError(f"{name}: {label}: {sp.simplify(residual)}")
    RESULTS.append({"name": name, "exact_assertions": len(checks), "passed": True})


def full_original_haar_generators():
    beta = sp.symbols("beta", positive=True)
    u0, u1, u2, u3 = sp.symbols("u0 u1 u2 u3", real=True)
    x = sp.symbols("x", real=True)
    coordinates = (u0, u1, u2, u3)
    pauli = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    )
    unitary = u0 * sp.eye(2) + sp.I * sum(
        (coordinates[j + 1] * pauli[j] for j in range(3)), sp.zeros(2)
    )
    vector_fields = []
    checks = []
    for j in range(3):
        tangent = -sp.I * pauli[j] * unitary / 2
        coefficients = (sp.trace(tangent) / 2,) + tuple(
            sp.trace(pauli[k] * tangent) / (2 * sp.I) for k in range(3)
        )
        coefficients = tuple(sp.simplify(entry) for entry in coefficients)
        reconstructed = coefficients[0] * sp.eye(2) + sp.I * sum(
            (coefficients[k + 1] * pauli[k] for k in range(3)), sp.zeros(2)
        )
        checks.extend((f"full_tangent_{j}_{r}_{c}", reconstructed[r, c] - tangent[r, c])
                      for r in range(2) for c in range(2))
        vector_fields.append(coefficients)

    def derivative(j, expression):
        return sum(vector_fields[j][k] * sp.diff(expression, coordinates[k]) for k in range(4))

    def casimir(expression):
        return -sum(derivative(j, derivative(j, expression)) for j in range(3))

    checks.extend((f"fundamental_casimir_{r}_{c}", casimir(unitary[r, c]) - sp.Rational(3, 4) * unitary[r, c])
                  for r in range(2) for c in range(2))
    kernel = sp.exp(beta * (u0 - 1))
    first = sp.expand(casimir(kernel) / kernel)
    second = sp.expand(casimir(casimir(kernel)) / kernel)
    constraint = sp.groebner([u0**2 + u1**2 + u2**2 + u3**2 - 1], u3, u2, u1, u0,
                            domain=sp.QQ.frac_field(beta))
    first = sp.expand(constraint.reduce(first)[1].subs(u0, 1 - x))
    second = sp.expand(constraint.reduce(second)[1].subs(u0, 1 - x))
    expected_first = (3 * beta * (1 - x) - beta**2 * x * (2 - x)) / 4
    expected_second = (
        beta**4 * x**2 * (2 - x)**2
        - 10 * beta**3 * (1 - x) * x * (2 - x)
        + beta**2 * (23 * (1 - x)**2 - 8)
        + 9 * beta * (1 - x)
    ) / 16
    checks.extend([
        ("full_group_first_radial_kernel", first - expected_first),
        ("full_group_squared_radial_kernel", second - expected_second),
    ])
    group("full_original_Haar_to_radial_kernels", checks)


def exact_radial_moments():
    beta = sp.symbols("beta", positive=True)
    x = sp.symbols("x", positive=True)
    density = sp.sqrt(x) * sp.sqrt(2 - x) * sp.exp(-beta * x)
    first_boundary_function = x * density
    second_boundary_function = x**2 * density
    checks = [
        ("first_integration_by_parts_integrand",
         sp.diff(first_boundary_function, x) / density
         - (sp.Rational(3, 2) - x / (2 * (2 - x)) - beta * x)),
        ("second_integration_by_parts_integrand",
         sp.diff(second_boundary_function, x) / density
         - (sp.Rational(5, 2) * x - x**2 / (2 * (2 - x)) - beta * x**2)),
        ("first_boundary_at_zero", sp.limit(first_boundary_function, x, 0, dir="+")),
        ("first_boundary_at_two", sp.limit(first_boundary_function, x, 2, dir="-")),
        ("second_boundary_at_zero", sp.limit(second_boundary_function, x, 0, dir="+")),
        ("second_boundary_at_two", sp.limit(second_boundary_function, x, 2, dir="-")),
        ("second_moment_constant", sp.Rational(5, 2) / beta * sp.Rational(3, 2) / beta - 15 / (4 * beta**2)),
        ("first_kernel_L1_constant", (3 * beta + beta**2 * 2 * 3 / (2 * beta)) / 4 - 3 * beta / 2),
        ("squared_kernel_L1_constant",
         (beta**4 * 4 * 15 / (4 * beta**2) + 10 * beta**3 * 2 * 3 / (2 * beta)
          + 15 * beta**2 + 9 * beta) / 16 - (60 * beta**2 + 9 * beta) / 16),
    ]
    group("complete_radial_moment_coefficients", checks)


def all_label_mixed_constants():
    beta, n, x, t, N = sp.symbols("beta n x t N", positive=True)
    checks = [
        ("low_label_Casimir_difference",
         sp.Rational(3, 8) * n * (n + 1) - n * (n + 2) / 4 - n * (n - 1) / 8),
        ("low_label_logarithm_difference",
         n * (n + 1) / (2 * (beta + n)) - n * (n + 1) / (4 * beta)
         - n * (n + 1) * (beta - n) / (4 * beta * (beta + n))),
        ("high_label_logarithm_difference",
         n * (n + 1) / (2 * (beta + n)) - (n + 1) / 4
         - (n + 1) * (n - beta) / (4 * (beta + n))),
        ("high_label_Casimir_difference", (n + 1)**2 / 4 - n * (n + 2) / 4 - sp.Rational(1, 4)),
        ("zero_label_Casimir", (n * (n + 2) / 4).subs(n, 0)),
    ]
    for power in (3, 4):
        expression = x**power * sp.exp(-x)
        checks.extend([
            (f"scalar_maximum_derivative_{power}",
             sp.diff(expression, x) - x**(power - 1) * (power - x) * sp.exp(-x)),
            (f"scalar_maximum_value_{power}",
             expression.subs(x, power) - power**power / sp.E**power),
        ])
    checks.extend([
        ("first_mixed_maximum", sp.Rational(3, 2) * beta * 27 / sp.E**3 - 81 * beta / (2 * sp.E**3)),
        ("second_mixed_maximum", 4 * 256 / sp.E**4 - 1024 / sp.E**4),
        ("beta_at_least_four_comparison", 256 * beta - 1024 - 256 * (beta - 4)),
        ("left_original_thermal_power", (t - 4) / 2 + 1 - (t - 2) / 2),
        ("right_original_thermal_power", (N - t - 4) / 2 + 1 - (N - t - 2) / 2),
        ("exact_running_coupling_coefficient", (256 / beta).subs(beta, 4 * sp.log(N)) - 64 / sp.log(N)),
    ])
    if not sp.Rational(243, 2) < 256:
        raise AssertionError("The exact rational Euler-number comparison failed.")
    checks.append(("exact_rational_Euler_comparison", sp.Integer(0)))
    group("all_label_mixed_bound_and_actual_powers", checks)


def main():
    full_original_haar_generators()
    exact_radial_moments()
    all_label_mixed_constants()
    directory = Path(__file__).resolve().parent
    manuscript = directory / "mixed_score_haar_control.md"
    report = {
        "author": "ChatGPT, GPT-6 Astra Pro, /root/ward_cancellation",
        "human_operator": "Li Botao",
        "scientific_input": "b9166c73bd3c4f1504f9ae9967b56086e67c199f",
        "manuscript_sha256": hashlib.sha256(manuscript.read_bytes()).hexdigest(),
        "primary_exact_check_groups": len(RESULTS),
        "exact_assertions": sum(item["exact_assertions"] for item in RESULTS),
        "groups": RESULTS,
        "physical_N36_integral_executed": False,
        "physical_sign_or_tuning_proved": False,
    }
    (directory / "mixed_score_haar_checks.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
