#!/usr/bin/env python3
"""Exact finite checks for the compact-whitening proof.

Human operator: Li Botao. AI author: ChatGPT, GPT-6 Astra Pro,
background-locality agent. The analytic all-volume statements are in the
companion proof; this program checks only the finite identities listed.
"""

from fractions import Fraction
import json
from pathlib import Path

import sympy as sp


def convolve(first, second):
    result = [Fraction(0) for _ in range(len(first) + len(second) - 1)]
    for i, left in enumerate(first):
        for j, right in enumerate(second):
            result[i + j] += left * right
    return result


def main():
    cases = []
    coefficient_count = 0
    for layers in range(1, 7):
        power = Fraction(1, 2 * layers)
        for degree in range(1, 7):
            coefficients = [Fraction(1)]
            for index in range(1, degree + 1):
                coefficients.append(
                    coefficients[-1] * (power + index - 1) / index
                )
                assert 0 < coefficients[-1] <= power
            product = [Fraction(1)]
            for _ in range(2 * layers):
                product = convolve(product, coefficients)
            assert all(0 <= value <= 1 for value in product)
            assert product[: degree + 1] == [Fraction(1)] * (degree + 1)
            residual = [Fraction(0)] * (len(product) + 1)
            for index, value in enumerate(product):
                residual[index] += value
                residual[index + 1] -= value
            residual[0] -= 1
            assert all(value == 0 for value in residual[: degree + 1])
            assert all(abs(value) <= 1 for value in residual)
            assert residual[-1] == -product[-1]
            coefficient_count += len(product) + len(residual)
            cases.append({
                "layers": layers,
                "degree": degree,
                "fractional_power": str(power),
                "convolution_degree": len(product) - 1,
                "residual_degree": len(residual) - 1,
                "first_nonzero_residual": str(residual[degree + 1]),
            })

    # Free noncommuting matrix symbols: no commutative Lie reduction.
    first, second = sp.symbols("first second", commutative=False)
    parameter = sp.symbols("parameter", commutative=True)
    half = 1 + parameter * second / 2 + parameter**2 * second**2 / 8
    middle = 1 + parameter * first + parameter**2 * first**2 / 2
    product = sp.expand(half * middle * half)
    symmetric_coefficients = [
        sp.expand(product.coeff(parameter, index)) for index in range(3)
    ]
    expected = [1, first + second, (first + second)**2 / 2]
    symmetry_residuals = [
        sp.expand(left - right)
        for left, right in zip(symmetric_coefficients, expected)
    ]
    assert symmetry_residuals == [0, 0, 0]

    radius = sp.symbols("radius")
    geometric = 1 / (1 - radius)
    for _ in range(4):
        geometric = sp.diff(radius * geometric, radius)
    closed_form = (
        1 + 11 * radius + 11 * radius**2 + radius**3
    ) / (1 - radius)**5
    generating_residual = sp.factor(geometric - closed_form)
    assert generating_residual == 0

    adjoint_majorant = (
        Fraction(1, 2)
        * (Fraction(16, 15) + Fraction(81, 64))
        * Fraction(16, 15)
    )
    assert adjoint_majorant == Fraction(2239, 1800) < Fraction(3, 2)
    assert Fraction(3, 2) * Fraction(9, 8) * 2 < 4
    assert Fraction(244 * 3, 8) == Fraction(183, 2)
    assert Fraction(8, 64) == Fraction(1, 8)

    certificate = {
        "input_commit": "3a1ef24ce9aa14136449c3935b159c9be1332f9c",
        "scope": (
            "finite rational convolution cases and exact noncommuting "
            "second-order identities; not an all-volume proof"
        ),
        "arithmetic": "exact rational and symbolic",
        "convolution_cases": cases,
        "total_convolution_and_residual_coefficients": coefficient_count,
        "symmetric_group_map_second_order_residuals": [
            str(value) for value in symmetry_residuals
        ],
        "fourth_power_generating_function_residual": str(generating_residual),
        "complete_adjoint_majorant": str(adjoint_majorant),
        "compact_stability_cell_constant": "183/2",
        "all_finite_checks_pass": True,
    }
    output = Path(__file__).with_name(
        "finite_depth_compact_whitening_certificate.json"
    )
    output.write_text(
        json.dumps(certificate, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps({
        "passed": True,
        "convolution_cases": len(cases),
        "exact_coefficients": coefficient_count,
        "noncommuting_second_order_residuals": ["0", "0", "0"],
        "certificate": output.name,
    }))


if __name__ == "__main__":
    main()
