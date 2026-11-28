#!/usr/bin/env python3
"""Exact full-color and differential-algebra checks of the source identity.

The operator-valued middle source retains its order.  The general proof
applies to its complete Fock matrix and open spinor index.  These checks
do not evaluate or replace a physical gauge/source integral.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNT: dict[str, int] = {}
DETAIL: dict[str, object] = {}


def check(group, value):
    assert value, group
    COUNT[group] = COUNT.get(group, 0) + 1


def zero(group, value):
    check(group, s.simplify(s.expand(value)) == 0)


PAULI = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]),
         s.Matrix([[1, 0], [0, -1]])]
GENERATOR = [-s.I * matrix / 2 for matrix in PAULI]
Q = s.symbols("q0:4", real=True)
V = s.symbols("v0:4", real=True)
BETA = s.symbols("beta", positive=True)
U = Q[0] * s.eye(2) + 2 * sum((Q[j + 1] * GENERATOR[j] for j in range(3)), s.zeros(2))
OTHER = V[0] * s.eye(2) + 2 * sum((V[j + 1] * GENERATOR[j] for j in range(3)), s.zeros(2))


def derivative(direction, expression, right=False):
    result = -Q[direction + 1] * s.diff(expression, Q[0]) / 2
    for component in range(3):
        coefficient = Q[0] * int(component == direction)
        coefficient += (-1 if right else 1) * sum(
            s.LeviCivita(direction, j, component) * Q[j + 1] for j in range(3))
        result += coefficient * s.diff(expression, Q[component + 1]) / 2
    return s.expand(result)


def complete_matrix_and_lie_conventions():
    group = "complete_SU2_matrix_and_Haar_conventions"
    for j in range(3):
        for row in range(2):
            for column in range(2):
                zero(group, derivative(j, U[row, column]) - (GENERATOR[j] * U)[row, column])
                zero(group, derivative(j, U[row, column], True) - (U * GENERATOR[j])[row, column])
        zero(group, derivative(j, sum(q * q for q in Q)))
        zero(group, derivative(j, sum(q * q for q in Q), True))
        for k in range(3):
            zero(group, s.trace(GENERATOR[j] * GENERATOR[k]) + s.Rational(1, 2) * int(j == k))
            for ell in range(3):
                zero(group, s.trace(GENERATOR[j] * GENERATOR[k] * GENERATOR[ell])
                     + s.LeviCivita(j, k, ell) / 4)
            for q in Q:
                zero(group, derivative(j, derivative(k, q)) - derivative(k, derivative(j, q))
                     + sum(s.LeviCivita(j, k, ell) * derivative(ell, q) for ell in range(3)))
                zero(group, derivative(j, derivative(k, q, True), True)
                     - derivative(k, derivative(j, q, True), True)
                     - sum(s.LeviCivita(j, k, ell) * derivative(ell, q, True) for ell in range(3)))
                zero(group, derivative(j, derivative(k, q, True)) - derivative(k, derivative(j, q), True))
    scalar = s.trace(U.conjugate().T * OTHER) / 2 - 1
    outgoing = scalar * s.eye(2)
    incoming = scalar * s.eye(2)
    for j in range(3):
        left_kernel_score = -BETA * s.trace(GENERATOR[j] * OTHER * U.conjugate().T) / 2
        right_kernel_score = -BETA * s.trace(GENERATOR[j] * U.conjugate().T * OTHER) / 2
        outgoing -= 4 * GENERATOR[j] * left_kernel_score / BETA
        incoming += 4 * GENERATOR[j] * right_kernel_score / BETA
    for row in range(2):
        for column in range(2):
            zero(group, outgoing[row, column] - (U * OTHER.conjugate().T - s.eye(2))[row, column])
            zero(group, incoming[row, column] - (U.conjugate().T * OTHER - s.eye(2))[row, column])
    DETAIL[group] = {"all_fundamental_matrix_entries": True, "all_three_color_generators": True,
                     "original_left_bracket_sign": -1, "original_right_bracket_sign": 1,
                     "one_bond_Wilson_scalar_and_vector_parts_exact": True}


def noncommuting_full_color_trace():
    group = "complete_color_trace_with_noncommuting_middle_source"
    scalar = s.Symbol("one_bond_kinetic_derivative", commutative=False)
    source = s.Symbol("complete_source", commutative=False)
    electric = [s.Symbol("haar_kernel_" + str(j), commutative=False) for j in range(3)]
    for sign in (-1, 1):
        full = scalar * s.eye(2)
        for j in range(3):
            full += sign * 4 * GENERATOR[j] * electric[j] / BETA
        for j in range(3):
            exact = s.trace(GENERATOR[j] * full * (source * s.eye(2)) * full)
            claimed = -sign * 2 * (scalar * source * electric[j] + electric[j] * source * scalar) / BETA
            claimed -= 4 * sum((s.LeviCivita(k, ell, j) * electric[k] * source * electric[ell]
                                for k in range(3) for ell in range(3)), s.S.Zero) / BETA ** 2
            zero(group, exact - claimed)
    DETAIL[group] = {"source_is_noncommuting_symbol": True,
                    "both_outgoing_and_incoming_signs": True,
                    "all_color_contractions": True, "coincident_source_order_preserved": True}


def complete_source_product_rule():
    group = "arbitrary_source_derivative_and_full_current_regrouping"
    source = s.Function("complete_source")(*Q)
    test = s.Function("complete_test_section")(*Q)
    for right in (False, True):
        for j in range(3):
            whole = sum((s.LeviCivita(k, ell, j)
                         * derivative(k, source * derivative(ell, test, right), right)
                         for k in range(3) for ell in range(3)), s.S.Zero)
            first_source = sum((s.LeviCivita(k, ell, j) * derivative(k, source, right)
                                * derivative(ell, test, right)
                                for k in range(3) for ell in range(3)), s.S.Zero)
            zero(group, whole - first_source - (1 if right else -1) * source * derivative(j, test, right))
    f, left, right, score_e, score_b, cross_e, cross_b = s.symbols(
        "source left right score_e score_b source_derivative_cross_e source_derivative_cross_b",
        commutative=False)
    outgoing = 2 * (score_e * f * left + left * f * score_e) / BETA
    outgoing += 4 * f * left / BETA ** 2 - 4 * cross_e / BETA ** 2
    incoming = -2 * (score_b * f * right + right * f * score_b) / BETA
    incoming -= 4 * f * right / BETA ** 2 + 4 * cross_b / BETA ** 2
    electric = ((left + right) * f + f * (left + right)) / BETA
    derivative_f = (left + right) * f - f * (left + right)
    claimed = -electric / BETA + derivative_f / BETA ** 2
    claimed -= (score_e * f * left + left * f * score_e
                + score_b * f * right + right * f * score_b) / BETA
    claimed += 2 * (cross_e - cross_b) / BETA ** 2
    zero(group, (-outgoing + incoming) / 2 - claimed)
    DETAIL[group] = {"arbitrary_full_coefficient_functions": True,
                    "only_one_source_occurs_so_entrywise_derivation_retains_every_Fock_entry": True,
                    "open_spinor_index_unchanged": True,
                    "both_source_derivative_remainders_retained": True,
                    "coefficient_of_original_electric_mark_in_quadratic_remainder": "-1/beta",
                    "full_one_bond_kinetic_cross_terms_retained": True}


def main():
    complete_matrix_and_lie_conventions()
    noncommuting_full_color_trace()
    complete_source_product_rule()
    proof = ROOT / "complete_color_traced_remainder.md"
    payload = {"status": "passed", "group_count": len(COUNT),
               "internal_assertions": sum(COUNT.values()), "assertions_by_group": COUNT,
               "results": DETAIL, "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
               "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "scope": {"exact_operator_algebra_checks_only": True,
                         "original_gauge_integral_evaluated": False,
                         "relative_current_smallness_proved": False,
                         "numerator_sign_or_tuned_mass_proved": False,
                         "score_credit": "0"}}
    (ROOT / "complete_color_traced_remainder_certificate.json").write_text(
        json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": payload["status"], "groups": payload["group_count"],
                      "internal_assertions": payload["internal_assertions"],
                      "assertions_by_group": COUNT, "score_credit": "0"}, sort_keys=True))


if __name__ == "__main__":
    main()
