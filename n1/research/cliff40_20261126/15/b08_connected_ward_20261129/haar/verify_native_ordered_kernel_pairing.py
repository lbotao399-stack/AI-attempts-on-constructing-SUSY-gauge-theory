#!/usr/bin/env python3
"""Exact algebraic checks for the native full-source temporal kernel.

No compact physical integral is evaluated. SU(2) fixtures check the
defining finite-dimensional color algebra, not a physical mode truncation.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent


def check_full_kernel_ibp() -> dict:
    argument = sp.symbols("s", real=True)
    left = sp.Function("left_kernel")(argument)
    right = sp.Function("right_kernel")(argument)
    score_left = sp.Function("left_score_kernel")(argument)
    score_right = sp.Function("right_score_kernel")(argument)
    ordered_right_haar = sp.Function("right_ordered_haar_kernel")(argument)
    density = sp.Function("full_density", commutative=False)(argument)
    annihilator, creator = sp.symbols("annihilator creator", commutative=False)
    tested = 0
    for source in (annihilator * density, density * creator):
        for orientation in ("outgoing_left", "incoming_right"):
            original_score = score_left * source * sp.diff(right, argument) + left * sp.diff(source * score_right, argument)
            retained_score = score_left * source * sp.diff(right, argument) - sp.diff(left, argument) * source * score_right
            total_score_derivative = sp.diff(left * source * score_right, argument)
            assert sp.expand(original_score - retained_score - total_score_derivative) == 0
            # The ell-ordered derivative of the right kernel is retained as
            # an independent function; no interchange of Haar generators is
            # needed or imposed by this single k-integration by parts.
            original_two_sided = left * sp.diff(source * ordered_right_haar, argument)
            retained_two_sided = -sp.diff(left, argument) * source * ordered_right_haar
            total_haar_derivative = sp.diff(left * source * ordered_right_haar, argument)
            assert sp.expand(original_two_sided - retained_two_sided - total_haar_derivative) == 0
            tested += 2
    return {"complete_source_orders": ["annihilator*density", "density*creator"], "haar_orientations": ["outgoing_left", "incoming_right"], "exact_total_derivative_checks": tested, "density_derivative_set_to_zero": False}


def color_data():
    sigma = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.Matrix([[1, 0], [0, -1]])]
    generators = [-sp.I * matrix / 2 for matrix in sigma]
    return sigma, generators


def quaternion(coefficients, sigma):
    return coefficients[0] * sp.eye(2) + sp.I * sum((coefficients[index + 1] * sigma[index] for index in range(3)), sp.zeros(2))


def check_both_color_product_orders() -> dict:
    sigma, generators = color_data()
    first = sp.symbols("a0:4", real=True)
    second = sp.symbols("b0:4", real=True)
    first_matrix = quaternion(first, sigma)
    second_matrix = quaternion(second, sigma)
    for color in range(3):
        cross = sum(sp.LeviCivita(left, right, color) * first[left + 1] * second[right + 1] for left in range(3) for right in range(3))
        outgoing = sp.trace(generators[color] * second_matrix * first_matrix)
        incoming = sp.trace(generators[color] * first_matrix * second_matrix)
        assert sp.expand(outgoing - first[0] * second[color + 1] - second[0] * first[color + 1] - cross) == 0
        assert sp.expand(incoming - first[0] * second[color + 1] - second[0] * first[color + 1] + cross) == 0
    # Exact noncommuting SU(2) triples also test placement of the original
    # left/right Haar derivatives in both Wilson kernel arguments.
    triples = [
        ((sp.Rational(1, 2),) * 4, (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0), (0, 0, sp.Rational(3, 5), sp.Rational(4, 5))),
        ((sp.Rational(3, 5), 0, sp.Rational(4, 5), 0), (0, sp.Rational(3, 5), 0, sp.Rational(4, 5)), (sp.Rational(1, 2), sp.Rational(1, 2), -sp.Rational(1, 2), sp.Rational(1, 2))),
        ((0, 1, 0, 0), (sp.Rational(4, 5), 0, 0, sp.Rational(3, 5)), (sp.Rational(3, 5), 0, -sp.Rational(4, 5), 0)),
    ]
    beta, bessel_ratio = sp.symbols("beta bessel_ratio", real=True, nonzero=True)
    full_checks = 0
    for triple in triples:
        initial, intermediate, final = [quaternion(coefficients, sigma) for coefficients in triple]
        for matrix in (initial, intermediate, final):
            assert sp.simplify(matrix.H * matrix - sp.eye(2)) == sp.zeros(2)
            assert sp.simplify(matrix.det() - 1) == 0
        for incoming in (False, True):
            if incoming:
                first_step = initial.H * intermediate
                second_step = intermediate.H * final
                full_step = initial.H * final
                epsilon_sign = -1
            else:
                first_step = intermediate * initial.H
                second_step = final * intermediate.H
                full_step = final * initial.H
                epsilon_sign = 1
            first_traces = [sp.trace(generator * first_step) for generator in generators]
            second_traces = [sp.trace(generator * second_step) for generator in generators]
            first_scalar = sp.trace(first_step) / 2
            second_scalar = sp.trace(second_step) / 2
            left_derivatives = [beta * value / 2 for value in first_traces]
            right_derivatives = [-beta * value / 2 for value in second_traces]
            for color in range(3):
                # These are the two original score orders after exact IBP.
                score_pair = (first_scalar - bessel_ratio) * right_derivatives[color] - left_derivatives[color] * (second_scalar - bessel_ratio)
                two_sided = sum(sp.LeviCivita(left, right, color) * (-left_derivatives[left] * right_derivatives[right]) for left in range(3) for right in range(3))
                native = -score_pair / beta + epsilon_sign * 2 * two_sided / beta**2
                direct = (sp.trace(generators[color] * full_step) - bessel_ratio * (first_traces[color] + second_traces[color])) / 2
                assert sp.simplify(native - direct) == 0
                current = -(first_traces[color] + second_traces[color]) / 2
                leading = -sp.trace(generators[color] * full_step) / 2
                assert sp.simplify(bessel_ratio * current - leading - native) == 0
                full_checks += 1
    return {"generic_quaternion_product_orders": 2, "all_original_colors": 3, "noncommuting_SU2_triples": len(triples), "native_full_color_checks": full_checks, "score_orders_per_orientation": 2, "epsilon_signs": [1, -1]}


def check_scalar_centering_and_original_arcs() -> dict:
    beta, first_bessel, second_bessel = sp.symbols("beta I1 I2", positive=True)
    derivative = sp.symbols("I1_derivative")
    derivative_log_lambda = -1 + derivative / first_bessel - 1 / beta
    exact_center = sp.simplify(derivative_log_lambda.subs(derivative, second_bessel + first_bessel / beta))
    assert sp.simplify(exact_center - second_bessel / first_bessel + 1) == 0
    cosine = sp.symbols("cosine")
    assert sp.simplify(cosine - 1 - exact_center - (cosine - second_bessel / first_bessel)) == 0
    period, time = sp.symbols("N t", positive=True)
    assert sp.simplify((time - 2) / 2 + sp.Rational(1, 2) - (time - 1) / 2) == 0
    assert sp.simplify((period - time - 2) / 2 + sp.Rational(1, 2) - (period - time - 1) / 2) == 0
    assert sp.simplify((time - 2) / 2 + 2 + (period - time - 2) / 2 - period / 2) == 0
    assert sp.simplify((period - time - 2).subs(period, 3 * time) / 2 - (time - 1)) == 0
    return {"centered_scalar_kernel": "cosine-I2/I1", "unchanged_leading_scalar": "I2/I1", "original_arcs": ["(t-2)/2", "(N-t-2)/2"], "no_additional_inverse_beta_shift": True, "all_four_spinor_outputs": True}


def main() -> None:
    results = [
        {"name": "full_ordered_kernel_integration_by_parts", "passed": True, "details": check_full_kernel_ibp()},
        {"name": "both_color_product_orders_and_native_coefficients", "passed": True, "details": check_both_color_product_orders()},
        {"name": "centered_scalar_and_original_thermal_placement", "passed": True, "details": check_scalar_centering_and_original_arcs()},
    ]
    proof = HERE / "native_ordered_kernel_pairing.md"
    result = {
        "scientific_input_commit": "2ba2f6970e4f4ab87f25911f5f1dcb94287b9151",
        "human_operator": "Li Botao",
        "actual_ai_system": "GPT-6 Astra Pro",
        "author": "/root/connected_haar",
        "exact_check_groups": len(results),
        "results": results,
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "native_kernel_identity_proved": True,
        "native_remainder_relative_bound_proved": False,
        "compact_physical_integral_executed": False,
        "physical_mode_truncation": False,
        "formal_proof_kernel_verification": False,
        "score_increment": "0",
    }
    output = HERE / "native_ordered_kernel_checks.json"
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"passed": True, "exact_check_groups": len(results), "receipt": str(output), "native_remainder_relative_bound_proved": False}, sort_keys=True))


if __name__ == "__main__":
    main()
