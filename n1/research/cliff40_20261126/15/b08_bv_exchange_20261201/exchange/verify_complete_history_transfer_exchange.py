#!/usr/bin/env python3
"""Read-only exact algebra checks for complete_history_transfer_exchange.md.

The symbolic contractions stand for entire four-spinor sources. No physical
transfer eigenvalue or Haar integral is assigned a numerical value. These
checks do not establish the missing physical signed anchor.
"""

from __future__ import annotations

import argparse
import json

import sympy as sp


def zero(expression: sp.Expr) -> None:
    assert sp.cancel(sp.expand(expression)) == 0


def complete_independent_histories() -> dict[str, object]:
    # Three independent transitions are kept before multiplying the two sums.
    weight = sp.symbols("weight0:3", positive=True)
    difference = sp.symbols("difference0:3", real=True)
    arc_ratio = sp.symbols("arc_ratio0:3", real=True)
    current = sp.symbols("current0:3", real=True)
    gamma_current = sp.symbols("gamma_current0:3", real=True)
    electric = sp.symbols("electric0:3", real=True)
    gamma_electric = sp.symbols("gamma_electric0:3", real=True)
    ordinary_current_sum = sum(
        weight[i] * difference[i] * arc_ratio[i] * current[i]
        for i in range(3)
    )
    gamma_current_sum = sum(
        weight[i] * difference[i] * gamma_current[i] for i in range(3)
    )
    ordinary_electric_sum = sum(
        weight[i] * difference[i] * arc_ratio[i] * electric[i]
        for i in range(3)
    )
    gamma_electric_sum = sum(
        weight[i] * difference[i] * gamma_electric[i] for i in range(3)
    )
    original = (
        ordinary_current_sum * gamma_electric_sum
        - gamma_current_sum * ordinary_electric_sum
    )
    tensor = 0
    diagonal_only = 0
    for i in range(3):
        for j in range(3):
            term = (
                weight[i] * weight[j] * difference[i] * difference[j]
                * (
                    arc_ratio[i]
                    * (current[i] * gamma_electric[j]
                       - electric[i] * gamma_current[j])
                    + arc_ratio[j]
                    * (current[j] * gamma_electric[i]
                       - electric[j] * gamma_current[i])
                ) / 2
            )
            tensor += term
            if i == j:
                diagonal_only += term
    zero(original - tensor)
    assert sp.expand(original - diagonal_only) != 0

    # The original two temporal arcs, including both parities of N and t.
    r, s, norm = sp.symbols("r s norm", positive=True)
    periods = (36, 39)
    for period in periods:
        separation = period // 3

        def source_weight(time: int) -> sp.Expr:
            return (
                r ** (period - time - 2) * s ** (time - 2)
                + s ** (period - time - 2) * r ** (time - 2)
            ) * norm

        zero(
            source_weight(separation - 2)
            + source_weight(separation + 2)
            - 2 * source_weight(separation)
            - 4 * source_weight(separation)
            * ((r * r - s * s) / (2 * r * s)) ** 2
        )
        # Each ordered equal-eigenvalue term is retained in c2, and its
        # derivative second moment is zero, rather than removing its norm.
        diagonal_weight = r ** (period - 4) * norm
        zero(diagonal_weight + diagonal_weight - 2 * diagonal_weight)
        assert diagonal_weight != 0
    return {
        "name": "complete independent histories and original thermal moments",
        "status": "passed",
        "periods": list(periods),
        "matched_history_negative_control": "detected",
    }


def complete_gamma_exchange() -> dict[str, object]:
    first, second = sp.symbols("first second", positive=True)
    sinh_first = (first - 1 / first) / 2
    cosh_first = (first + 1 / first) / 2
    sinh_second = (second - 1 / second) / 2
    cosh_second = (second + 1 / second) / 2
    sinh_difference = (first / second - second / first) / 2
    sinh_sum = (first * second - 1 / (first * second)) / 2
    expected = {
        (1, 1): sinh_difference,
        (-1, -1): -sinh_difference,
        (1, -1): -sinh_sum,
        (-1, 1): sinh_sum,
    }
    for (gamma_first, gamma_second), value in expected.items():
        kernel = (
            sinh_first * cosh_second * gamma_second
            - cosh_first * sinh_second * gamma_first
        )
        zero(kernel - value)
        exchanged = (
            sinh_second * cosh_first * gamma_first
            - cosh_second * sinh_first * gamma_second
        )
        zero(kernel + exchanged)
    zero(sinh_difference.subs(second, first))
    assert sp.cancel(sinh_sum.subs(second, first)) != 0

    # Full Clifford tensor algebra; no spinor coordinate or state truncation.
    gamma_first, gamma_second, a, b = sp.symbols(
        "gamma_first gamma_second a b", real=True
    )
    kernel_square = sp.Poly(
        (a * gamma_second - b * gamma_first) ** 2,
        gamma_first, gamma_second,
    )
    reduced_square = sum(
        coefficient * gamma_first ** (powers[0] % 2)
        * gamma_second ** (powers[1] % 2)
        for powers, coefficient in kernel_square.terms()
    )
    zero(reduced_square - (a * a + b * b - 2 * a * b * gamma_first * gamma_second))

    # Physical parity compatibility alone does not force the source
    # determinant to vanish: both full mixed-to-current coefficients remain.
    first_source, second_source = sp.symbols(
        "first_source second_source", real=True
    )
    compatible_pair = -sinh_sum * (second_source - first_source)
    assert sp.cancel(compatible_pair.subs(second, first)) != 0

    # Equal energy ratios do not equate the two actual squared gaps.
    ratio, s1, s2 = sp.symbols("ratio s1 s2", positive=True)
    mismatch = (ratio * s2 - s2) ** 2 - (ratio * s1 - s1) ** 2
    zero(mismatch - (ratio - 1) ** 2 * (s2 * s2 - s1 * s1))
    assert sp.expand(mismatch) != 0
    return {
        "name": "complete Clifford exchange and retained squared-gap difference",
        "status": "passed",
        "all_four_gamma_pairs": "retained",
        "equal_gap_positive_form_negative_control": "detected",
        "scope": "algebraic source compatibility; no physical occupied transition assigned",
    }


def actual_current_remainder() -> dict[str, object]:
    weight = sp.symbols("weight0:3", positive=True)
    difference = sp.symbols("difference0:3", real=True)
    arc_ratio = sp.symbols("arc_ratio0:3", real=True)
    norm = sp.symbols("norm0:3", positive=True)
    gamma_norm = sp.symbols("gamma_norm0:3", real=True)
    residual_norm = sp.symbols("residual_norm0:3", positive=True)
    mixed_real = sp.symbols("mixed_real0:3", real=True)
    mixed_imaginary = sp.symbols("mixed_imaginary0:3", real=True)

    # This is the exact full tensor square, before the bound tanh^2 <= 1.
    tensor_square = sum(
        weight[i] * weight[j] * difference[i] ** 2 * difference[j] ** 2
        * (
            (arc_ratio[i] ** 2 + arc_ratio[j] ** 2) * norm[i] * norm[j]
            - 2 * arc_ratio[i] * arc_ratio[j] * gamma_norm[i] * gamma_norm[j]
        ) / 2
        for i in range(3) for j in range(3)
    )
    second = sum(weight[i] * difference[i] ** 2 * norm[i] for i in range(3))
    second_with_arc = sum(
        weight[i] * difference[i] ** 2 * arc_ratio[i] ** 2 * norm[i]
        for i in range(3)
    )
    gamma_mixed = sum(
        weight[i] * difference[i] ** 2 * arc_ratio[i] * gamma_norm[i]
        for i in range(3)
    )
    zero(tensor_square - (second * second_with_arc - gamma_mixed ** 2))
    zero(
        second ** 2 - tensor_square
        - ((second - second_with_arc) * second + gamma_mixed ** 2)
    )

    # The electric residual includes every transition, even when its current
    # vanishes. Expansion gives the complete complex Gram determinant.
    residual_tensor_square = sum(
        weight[i] * weight[j]
        * (
            norm[i] * residual_norm[j] + residual_norm[i] * norm[j]
            - 2 * (mixed_real[i] * mixed_real[j]
                   + mixed_imaginary[i] * mixed_imaginary[j])
        ) / 2
        for i in range(3) for j in range(3)
    )
    current_total = sum(weight[i] * norm[i] for i in range(3))
    residual_total = sum(weight[i] * residual_norm[i] for i in range(3))
    real_total = sum(weight[i] * mixed_real[i] for i in range(3))
    imaginary_total = sum(weight[i] * mixed_imaginary[i] for i in range(3))
    zero(
        residual_tensor_square
        - (current_total * residual_total - real_total ** 2 - imaginary_total ** 2)
    )
    zero_current_substitution = {
        norm[0]: 0, mixed_real[0]: 0, mixed_imaginary[0]: 0
    }
    retained = sp.expand(residual_tensor_square.subs(zero_current_substitution))
    assert retained.coeff(residual_norm[0]) != 0
    return {
        "name": "actual-current tensor square and complete electric remainder",
        "status": "passed",
        "remainder_constant": "1 times the exact original current second moment",
        "electric_only_zero_current_entries": "retained",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="read-only exact verification")
    parser.parse_args()
    groups = [
        complete_independent_histories(),
        complete_gamma_exchange(),
        actual_current_remainder(),
    ]
    print(json.dumps({
        "status": "passed",
        "primary_exact_groups": len(groups),
        "groups": groups,
        "physical_signed_anchor_evaluated": False,
        "continuous_physical_haar_integral_evaluated": False,
        "score_change": 0,
    }, indent=2))


if __name__ == "__main__":
    main()
