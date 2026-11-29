#!/usr/bin/env python3
"""Exact algebra audits; no physical representation truncation or gauge integral."""

from __future__ import annotations

import json
import platform
from pathlib import Path

import sympy as sp


def zero_matrix(matrix):
    return all(sp.expand(value) == 0 for value in matrix)


def lie_and_score_checks():
    imaginary = sp.I
    spin_one = [
        sp.Matrix([[0, 1, 0], [1, 0, 1], [0, 1, 0]]) / sp.sqrt(2),
        sp.Matrix([[0, -imaginary, 0], [imaginary, 0, -imaginary],
                   [0, imaginary, 0]]) / sp.sqrt(2),
        sp.diag(1, 0, -1),
    ]
    spin_half = [
        sp.Matrix([[0, 1], [1, 0]]) / 2,
        sp.Matrix([[0, -imaginary], [imaginary, 0]]) / 2,
        sp.diag(1, -1) / 2,
    ]
    hermitian = [sp.diag(one, half) for one, half in zip(spin_one, spin_half)]
    payload = [sp.Matrix(5, 5, sp.symbols(f"payload_{color}_0:25"))
               for color in range(3)]
    beta = sp.Symbol("beta", positive=True)
    score_one, score_half = sp.symbols("score_one score_half")
    score = sp.diag(score_one, score_one, score_one, score_half, score_half)
    lie_identities = 0
    casimir_identities = 0
    score_identities = 0
    missing_transverse_detected = 0
    incoming_epsilon_sign_detected = 0

    for lie_sign in (-1, 1):
        generators = [-lie_sign * imaginary * value for value in hermitian]
        casimir = -sum((value * value for value in generators), sp.zeros(5))
        assert casimir == sp.diag(2, 2, 2, sp.Rational(3, 4), sp.Rational(3, 4))
        for first in range(3):
            for second in range(3):
                expected = sum(
                    (lie_sign * sp.LeviCivita(first, second, third)
                     * generators[third] for third in range(3)), sp.zeros(5)
                )
                assert zero_matrix(generators[first] * generators[second]
                                   - generators[second] * generators[first] - expected)
                lie_identities += 1

        for color, source in enumerate(payload):
            electric = generators[color] * source + source * generators[color]
            completed_part = -sum(
                (generators[k] * electric * generators[k] for k in range(3)),
                sp.zeros(5),
            )
            transverse = sum(
                (generators[color] * (generators[k] * source - source * generators[k])
                 * generators[k]
                 - generators[k] * (generators[k] * source - source * generators[k])
                 * generators[color] for k in range(3)), sp.zeros(5),
            )
            epsilon = sum(
                (sp.LeviCivita(k, ell, color) * generators[k] * source * generators[ell]
                 for k in range(3) for ell in range(3)), sp.zeros(5),
            )
            quadratic = (casimir * source * generators[color]
                         + generators[color] * source * casimir)
            assert zero_matrix(quadratic - completed_part - transverse
                               - 2 * lie_sign * epsilon)
            casimir_identities += 1
            assert not zero_matrix(quadratic - completed_part - 2 * lie_sign * epsilon)
            missing_transverse_detected += 1
            if lie_sign == 1:
                assert not zero_matrix(quadratic - completed_part - transverse
                                       + 2 * lie_sign * epsilon)
                incoming_epsilon_sign_detected += 1

            retained_score = score - 2 * casimir / beta**2
            original = (-2 * lie_sign * epsilon / beta**2
                        - (score * source * generators[color]
                           + generators[color] * source * score) / beta)
            reassembled = (-2 * completed_part / beta**3
                           - 2 * transverse / beta**3
                           - lie_sign * (2 / beta**2 + 4 / beta**3) * epsilon
                           - (retained_score * source * generators[color]
                              + generators[color] * source * retained_score) / beta)
            assert zero_matrix(original - reassembled)
            score_identities += 1
            # The exact score eigenvalues remain independent: no quadratic replacement.
            assert score_one in retained_score.free_symbols
            assert score_half in retained_score.free_symbols

    return [
        {
            "name": "all_color_both_orientation_quadratic_casimir",
            "status": "passed",
            "auxiliary_direct_sum_dimensions": [3, 2],
            "full_matrix_entries_per_color": 25,
            "independent_source_coefficients": 75,
            "lie_bracket_checks": lie_identities,
            "casimir_identities": casimir_identities,
            "omitted_transverse_negative_controls": missing_transverse_detected,
            "incoming_epsilon_sign_negative_controls": incoming_epsilon_sign_detected,
            "physical_spectral_truncation": False,
        },
        {
            "name": "exact_score_add_subtract_and_native_reassembly",
            "status": "passed",
            "independent_score_eigenvalues": 2,
            "all_color_orientation_identities": score_identities,
            "electric_sandwich_coefficient": "2/beta**3",
            "transverse_coefficient": "-2/beta**3",
            "outgoing_minus_incoming_epsilon_coefficient": "2/beta**2+4/beta**3",
            "retained_score_order_coefficient": "-1/beta",
            "exact_score_remainder_retained": True,
            "asymptotic_score_replacement": False,
        },
    ]


def add_polynomial_term(polynomial, monomial, coefficient):
    polynomial[monomial] = sp.expand(polynomial.get(monomial, 0) + coefficient)
    if polynomial[monomial] == 0:
        del polynomial[monomial]


def left_derivative(polynomial, position):
    result = {}
    for monomial, coefficient in polynomial.items():
        if position in monomial:
            offset = monomial.index(position)
            add_polynomial_term(result, monomial[:offset] + monomial[offset + 1:],
                                (-1)**offset * coefficient)
    return result


def berezin_contact_checks():
    # Twelve marked site/color/spinor positions and twelve disjoint opposite positions.
    # The four opposite output rows have all twelve independent coefficients each.
    independent_bilinear = {(first, second): sp.Symbol(f"bilinear_{first}_{second}")
                            for first in range(12) for second in range(first + 1, 12)}
    opposite = [[sp.Symbol(f"opposite_{output}_{position}") for position in range(12)]
                for output in range(4)]
    checks = 0
    missing_factor_two_detected = 0
    opposite_derivatives_absent = 0

    for output in range(4):
        polynomial = {}
        for (first, second), coefficient in independent_bilinear.items():
            for position in range(12):
                # lambda^T A lambda = 2 sum_(first<second) A_first,second lambda_first lambda_second.
                add_polynomial_term(polynomial, (first, second, position + 12),
                                    2 * coefficient * opposite[output][position])
        assert len(polynomial) == 66 * 12
        for marked in range(12):
            expected = {}
            for other in range(12):
                if marked == other:
                    continue
                coefficient = (independent_bilinear[(marked, other)] if marked < other
                               else -independent_bilinear[(other, marked)])
                for position in range(12):
                    add_polynomial_term(expected, (other, position + 12),
                                        2 * coefficient * opposite[output][position])
            actual = left_derivative(polynomial, marked)
            assert actual == expected
            checks += 1
            assert actual != {monomial: coefficient / 2
                              for monomial, coefficient in expected.items()}
            missing_factor_two_detected += 1
            opposite_row = {(position + 12,): opposite[output][position]
                            for position in range(12)}
            assert left_derivative(opposite_row, marked) == {}
            opposite_derivatives_absent += 1

    return {
        "name": "complete_bilinear_derivative_and_separated_opposite_source",
        "status": "passed",
        "marked_majorana_positions": 12,
        "opposite_majorana_positions": 12,
        "full_spinor_outputs": 4,
        "independent_antisymmetric_bilinear_coefficients": 66,
        "independent_opposite_source_coefficients": 48,
        "ordered_cubic_monomials_per_output": 792,
        "complete_derivative_identities": checks,
        "opposite_source_separation_checks": opposite_derivatives_absent,
        "missing_bilinear_factor_negative_controls": missing_factor_two_detected,
        "berezin_integral_of_original_model_executed": False,
    }


def main():
    groups = lie_and_score_checks()
    groups.append(berezin_contact_checks())
    receipt = {
        "schema": "b08-force-current-quadratic-casimir-checks-v1",
        "input_commit": "673c63e3422c158c5b1def06541a77e08d8e5579",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/force_casimir_comparison",
        "runtime": {"python": platform.python_version(), "sympy": sp.__version__},
        "exact_scientific_check_groups": len(groups),
        "groups": groups,
        "scope": {
            "exact_operator_and_grassmann_algebra_only": True,
            "full_original_representations_retained_in_analytic_claim": True,
            "original_interacting_N36_integral_executed": False,
            "new_integrated_current_relative_bound": False,
            "new_same_mass_tuning": False,
            "scored_leaf_claimed": False,
        },
    }
    output = Path(__file__).with_name("quadratic_casimir_transverse_checks.json")
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"status": "passed", "exact_scientific_check_groups": len(groups),
                      "receipt": output.name, "physical_bound_proved": False}, sort_keys=True))


if __name__ == "__main__":
    main()
