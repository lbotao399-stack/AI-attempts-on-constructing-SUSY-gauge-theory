#!/usr/bin/env python3
"""Exact auxiliary algebra checks; not an original Wilson integral."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import sympy as sp


def require_zero(value: sp.Expr | sp.MatrixBase) -> None:
    entries = list(value) if isinstance(value, sp.MatrixBase) else [value]
    for entry in entries:
        if sp.simplify(entry) != 0:
            raise AssertionError(f"Nonzero exact residual: {entry}")


def diagonal_power(matrix: sp.MatrixBase, exponent: sp.Expr) -> sp.Matrix:
    if matrix != sp.diag(*matrix.diagonal()):
        raise AssertionError("The fixture requires its exact diagonal transfer.")
    return sp.diag(*(sp.Pow(value, exponent) for value in matrix.diagonal()))


def commutator(left: sp.MatrixBase, right: sp.MatrixBase) -> sp.Matrix:
    return left * right - right * left


def exact_checks() -> dict:
    # Group 1: the certificate after lambda=u^2, mu=v^2 is polynomial.
    first, second = sp.symbols("first second", nonnegative=True)
    for power in range(1, 25):
        complete_sum = sum(
            first ** (2 * index) * second ** (2 * (power - 1 - index))
            for index in range(power)
        ) - power * (first * second) ** (power - 1)
        squares = sum(
            (first * second) ** (2 * index)
            * (first ** (power - 1 - 2 * index)
               - second ** (power - 1 - 2 * index)) ** 2
            for index in range(power // 2)
        )
        require_zero(sp.expand(complete_sum - squares))

    # Group 2: two independent gauge factors and every auxiliary Fock state.
    identity = sp.eye(2)
    swap = sp.Matrix([[0, 1], [1, 0]])
    annihilator = sp.Matrix([[0, 1], [0, 0]])
    density = sp.diag(2, 1)
    density_half = sp.diag(sp.sqrt(2), 1)
    density_inverse_half = sp.diag(1 / sp.sqrt(2), 1)
    first_gauge = sp.diag(1, sp.Rational(1, 2))
    second_gauge = sp.diag(1, sp.Rational(1, 3))
    convolution = sp.kronecker_product(first_gauge, second_gauge, identity)
    transfer = sp.kronecker_product(first_gauge, second_gauge, density)
    outgoing = sp.kronecker_product(swap, identity, identity)
    incoming = sp.kronecker_product(identity, swap, identity)
    source_c = sp.kronecker_product(identity, identity, annihilator)
    source_creator = source_c.adjoint()
    full_density = sp.kronecker_product(identity, identity, density)
    full_density_half = sp.kronecker_product(identity, identity, density_half)
    full_density_inverse_half = sp.kronecker_product(
        identity, identity, density_inverse_half
    )
    require_zero(source_c * source_creator + source_creator * source_c - sp.eye(8))
    require_zero(source_c * source_c)
    if commutator(source_c, full_density) == sp.zeros(8):
        raise AssertionError("The auxiliary density must not commute with c.")
    require_zero(outgoing * incoming - incoming * outgoing)
    require_zero(outgoing * outgoing.adjoint() - sp.eye(8))
    require_zero(incoming * incoming.adjoint() - sp.eye(8))
    require_zero(full_density_half * convolution * full_density_half - transfer)
    annihilator_row = full_density_half * source_c * full_density_inverse_half
    creator_row = full_density_inverse_half * source_creator * full_density_half
    require_zero(annihilator_row - sp.sqrt(2) * source_c)
    require_zero(creator_row - sp.sqrt(2) * source_creator)
    require_zero(annihilator_row.adjoint() - creator_row)
    if source_c * full_density == full_density * source_c:
        raise AssertionError("Distinct source orders were accidentally identified.")
    middle_source = source_c * full_density + full_density * source_creator
    auxiliary_current = (
        full_density_half * convolution * middle_source
        * convolution * full_density_half
    )
    require_zero(
        auxiliary_current
        - sp.sqrt(2) * sp.kronecker_product(first_gauge ** 2, second_gauge ** 2, swap)
    )
    outgoing_square = (
        commutator(outgoing, transfer) * commutator(transfer, outgoing.adjoint())
    )
    incoming_square = (
        commutator(incoming.adjoint(), transfer) * commutator(transfer, incoming)
    )
    require_zero(
        outgoing_square
        - sp.Rational(1, 4) * sp.kronecker_product(identity, second_gauge ** 2, density ** 2)
    )
    require_zero(
        incoming_square
        - sp.Rational(4, 9) * sp.kronecker_product(first_gauge ** 2, identity, density ** 2)
    )
    if outgoing_square == sp.zeros(8) or incoming_square == sp.zeros(8):
        raise AssertionError("Both orientations must contribute nonzero terms.")
    orientation_difference = outgoing_square - incoming_square
    auxiliary_linked = -sp.Rational(1, 2) * (
        annihilator_row * orientation_difference + orientation_difference * creator_row
    )
    expected_linked = -sp.sqrt(2) / 2 * sp.kronecker_product(
        sp.Rational(1, 4) * sp.kronecker_product(identity, second_gauge ** 2)
        - sp.Rational(4, 9) * sp.kronecker_product(first_gauge ** 2, identity),
        swap,
    )
    require_zero(auxiliary_linked - expected_linked)

    # Group 3: exact original arc exponents, including an odd admitted N.
    period_receipts = []
    for period in (36, 39):
        separation = sp.Rational(period, 3)
        first_arc = (separation - 2) / 2
        second_arc = (period - separation - 2) / 2
        left_power = diagonal_power(transfer, first_arc)
        right_power = diagonal_power(transfer, second_arc)
        complete_current = left_power * auxiliary_current * right_power
        complete_linked = left_power * auxiliary_linked * right_power
        denominator = sp.simplify(sp.trace(complete_current.adjoint() * complete_current))
        signed_pairing = sp.simplify(sp.trace(complete_current.adjoint() * complete_linked))
        common_arcs = 2 ** (separation - 2) + 2 ** (period - separation - 2)
        first_weight = sp.Rational(1, 2) ** period
        second_weight = sp.Rational(1, 3) ** period
        expected_denominator = (
            2 * common_arcs * (1 + first_weight) * (1 + second_weight)
        )
        expected_pairing = -common_arcs * (
            sp.Rational(1, 4) * (1 + 4 * first_weight) * (1 + second_weight)
            - sp.Rational(4, 9) * (1 + first_weight) * (1 + 9 * second_weight)
        )
        expected_ratio = (
            -sp.Rational(1, 8) * (1 + 4 * first_weight) / (1 + first_weight)
            + sp.Rational(2, 9) * (1 + 9 * second_weight) / (1 + second_weight)
        )
        require_zero(denominator - expected_denominator)
        require_zero(signed_pairing - expected_pairing)
        require_zero(signed_pairing / denominator - expected_ratio)
        if expected_ratio <= sp.Rational(7, 144):
            raise AssertionError("The exact ratio must remain above 7/144.")
        period_receipts.append({
            "N": period,
            "t": str(separation),
            "left_arc": str(first_arc),
            "right_arc": str(second_arc),
            "denominator_positive": bool(denominator > 0),
            "ratio_greater_than_7_over_144": True,
        })
    first_weight, second_weight = sp.symbols("first_weight second_weight", positive=True)
    rational_ratio = (
        -sp.Rational(1, 8) * (1 + 4 * first_weight) / (1 + first_weight)
        + sp.Rational(2, 9) * (1 + 9 * second_weight) / (1 + second_weight)
    )
    expanded_ratio = (
        sp.Rational(7, 72)
        - sp.Rational(3, 8) * first_weight / (1 + first_weight)
        + sp.Rational(16, 9) * second_weight / (1 + second_weight)
    )
    require_zero(rational_ratio - expanded_ratio)
    if not 54 < 7 * 2 ** 36:
        raise AssertionError("The stated uniform exact bound failed.")
    return {
        "status": "pass",
        "exact_check_groups": 3,
        "groups": [
            "balanced_commutator_sum_of_squares",
            "complete_auxiliary_density_two_source_orders_two_orientations",
            "exact_two_arc_pairing_and_nonvanishing_ratio",
        ],
        "auxiliary_dimension": 8,
        "auxiliary_fock_states_retained": 2,
        "both_orientation_terms_nonzero": True,
        "both_source_orders_retained": True,
        "density_commutes_with_annihilator": False,
        "period_checks": period_receipts,
        "arbitrary_period_bound": "ratio > 7/144 for N >= 36",
        "original_wilson_integral_executed": False,
        "physical_current_relative_estimate_proved": False,
        "new_scored_leaf": None,
        "scope": "Auxiliary exact algebra only; not a Wilson counterexample.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Optional exact-check receipt path.")
    arguments = parser.parse_args()
    receipt = exact_checks()
    serialized = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if arguments.output is not None:
        arguments.output.write_text(serialized, encoding="utf-8")
    print(serialized, end="")


if __name__ == "__main__":
    main()
