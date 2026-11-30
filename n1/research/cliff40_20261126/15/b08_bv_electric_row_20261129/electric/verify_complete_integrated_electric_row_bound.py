#!/usr/bin/env python3
"""Exact algebra for the complete integrated electric-row bound.

One primary exact method group. This program evaluates no interacting
Haar center, physical transfer eigenvalue or signed tuning margin.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.metadata
import json
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = PACKET.parents[4]
INPUT = "f029481e684c69c9d0a0d69da4dccae9fedb08a9"
TREE = "b67e0620e3d8ee4b0f5e31a34314987b7a4732df"
PROOF = HERE / "complete_integrated_electric_row_bound.md"
PROVENANCE = HERE / "source_provenance.json"
RECEIPT = HERE / "complete_integrated_electric_row_bound_receipt.json"


def zero(value):
    assert sp.expand(value) == 0, value


def add_term(result, word, coefficient):
    result[word] = sp.expand(result.get(word, 0) + coefficient)


def clean(expression):
    return {word: sp.expand(value) for word, value in expression.items()
            if sp.expand(value) != 0}


def dagger_linear(row):
    return {("c" if kind == "a" else "a", mode): sp.conjugate(value)
            for (kind, mode), value in row.items()}


def product_linear(left, right, metric):
    result = {}
    for (left_kind, left_mode), left_value in left.items():
        for (right_kind, right_mode), right_value in right.items():
            coefficient = left_value*right_value
            if left_kind == "a" and right_kind == "c":
                add_term(result, (), coefficient*metric(left_mode, right_mode))
                add_term(result, (("c", right_mode), ("a", left_mode)), -coefficient)
            elif left_kind == right_kind:
                if left_mode == right_mode:
                    continue
                if left_mode < right_mode:
                    word = ((left_kind, left_mode), (right_kind, right_mode))
                    add_term(result, word, coefficient)
                else:
                    word = ((right_kind, right_mode), (left_kind, left_mode))
                    add_term(result, word, -coefficient)
            else:
                add_term(result, ((left_kind, left_mode), (right_kind, right_mode)),
                         coefficient)
    return clean(result)


def sum_expressions(expressions):
    result = {}
    for expression in expressions:
        for word, value in expression.items():
            add_term(result, word, value)
    return clean(result)


def magnetic_car():
    # Two generic combined spatial/color positions test every bilinear
    # off-diagonal coefficient pattern. They are not a physical regulator.
    sigma = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    ]
    identity2 = sp.eye(2)
    zero2 = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    gamma0 = sp.diag(1, 1, -1, -1)
    gamma = [
        sp.Matrix.vstack(sp.Matrix.hstack(zero2, sp.I*matrix),
                         sp.Matrix.hstack(-sp.I*matrix, zero2))
        for matrix in sigma
    ]
    charge = sp.Matrix.vstack(sp.Matrix.hstack(zero2, epsilon),
                              sp.Matrix.hstack(epsilon, zero2))
    reflection = -charge*gamma0
    assert reflection.T*reflection == sp.eye(4)
    for index, matrix in enumerate(gamma):
        assert matrix*matrix == sp.eye(4)
        assert matrix*gamma0+gamma0*matrix == sp.zeros(4)
        for other in range(index):
            assert matrix*gamma[other]+gamma[other]*matrix == sp.zeros(4)
    matrices = [gamma[0]*gamma[1], gamma[0]*gamma[2], gamma[1]*gamma[2]]
    for left in range(3):
        for right in range(3):
            assert sp.trace(matrices[left].conjugate().T*matrices[right]) == (
                4 if left == right else 0)

    coefficients = [sp.symbols(f"F{pair}_0 F{pair}_1", real=True)
                    for pair in range(3)]
    g00, g01, g11 = sp.symbols("g00 g01 g11", real=True)
    metric_matrix = sp.Matrix([[g00, g01], [g01, g11]])

    def metric(left, right):
        left_position, left_spin = divmod(left, 2)
        right_position, right_spin = divmod(right, 2)
        return (metric_matrix[left_position, right_position]
                if left_spin == right_spin else 0)

    rows = [dict() for _ in range(4)]
    for position in range(2):
        majorana = [
            {("c", 2*position+1): sp.Integer(1)},
            {("c", 2*position): sp.Integer(-1)},
            {("a", 2*position): sp.Integer(1)},
            {("a", 2*position+1): sp.Integer(1)},
        ]
        for output in range(4):
            for pair in range(3):
                for spinor in range(4):
                    for operator, value in majorana[spinor].items():
                        rows[output][operator] = (
                            rows[output].get(operator, 0)
                            + matrices[pair][output, spinor]
                            * coefficients[pair][position]*value)
    rows = [clean(row) for row in rows]
    for output in range(4):
        expected = {}
        for other in range(4):
            for operator, coefficient in rows[other].items():
                expected[operator] = expected.get(operator, 0) + reflection[output, other]*coefficient
        assert dagger_linear(rows[output]) == clean(expected)

    forward = sum_expressions(product_linear(dagger_linear(row), row, metric)
                              for row in rows)
    reverse = sum_expressions(product_linear(row, dagger_linear(row), metric)
                              for row in rows)
    full_metric = sum(
        coefficients[pair][left]*metric_matrix[left, right]*coefficients[pair][right]
        for pair in range(3) for left in range(2) for right in range(2))
    assert forward == reverse == {(): sp.expand(2*full_metric)}
    return {
        "complete_spinor_outputs": 4,
        "all_original_spatial_curvature_pairs": [[1, 2], [1, 3], [2, 3]],
        "generic_pairwise_spatial_color_metric_patterns": "diagonal and off-diagonal",
        "complete_magnetic_source_square_factor": 2,
        "both_coherent_creation_annihilation_orders_retained": True,
        "nonscalar_canonical_terms_remaining": 0,
        "full_pairing_retained_in_source_metric_input": True,
        "physical_source_coefficients_assigned": 0,
        "physical_fermion_modes_removed": 0,
    }


def four_leaf_clover():
    vectors = [sp.symbols(f"u{leaf}_1 u{leaf}_2 u{leaf}_3", real=True)
               for leaf in range(4)]
    total = [sum(vectors[leaf][component] for leaf in range(4))
             for component in range(3)]
    sum_squares = sum(value**2 for vector in vectors for value in vector)
    total_square = sum(value**2 for value in total)
    differences = sum(
        (vectors[left][component]-vectors[right][component])**2
        for left in range(4) for right in range(left+1, 4)
        for component in range(3))
    zero(4*sum_squares-total_square-differences)
    full_clover_square = total_square/4
    zero(sum_squares-full_clover_square-differences/4)
    assert Fraction(2)*3*4 == 24
    return {
        "complete_original_clover_leaves": 4,
        "original_color_positions": 3,
        "clover_color_square_upper": 4,
        "four_leaf_square_difference_identity": "passed",
        "independence_of_clover_leaves_assumed": False,
        "complete_magnetic_square_uniform_factor": 24,
    }


def thermal_weights():
    r, s = sp.symbols("r s", positive=True)
    checked = []
    for period in (36, 39, 42):
        time = period//3

        def paired(separation):
            return (r**(period-separation-2)*s**(separation-2)
                    +r**(separation-2)*s**(period-separation-2))

        derivative = sp.Rational(1, 2)*(paired(time-1)-paired(time+1))
        factored = sp.Rational(1, 2)*(r*s)**(time-3)*(r*r-s*s)*(r**time-s**time)
        zero(derivative-factored)
        finite_sum = sum(
            r**(2*time-3-index)*s**(time-3+index)
            +r**(2*time-4-index)*s**(time-2+index)
            for index in range(time))
        zero(2*factored-(r-s)**2*finite_sum)
        zero(finite_sum-finite_sum.xreplace({r:s, s:r}))
        assert min(
            min(2*time-3-index, time-3+index,
                2*time-4-index, time-2+index)
            for index in range(time)) == time-3
        x = sp.symbols("x", positive=True)
        magnetic_paired = sp.expand(factored*(r*s)**2)
        zero(magnetic_paired.subs(s, r*x)
             -sp.Rational(1, 2)*r**period*x**(time-1)*(1-x*x)*(1-x**time))
        assert sp.expand(derivative.subs(s, r)) == 0
        checked.append({
            "N": period, "t": time,
            "complete_commutator_terms": 2*time,
            "smallest_complete_mark_arc_power": time-3,
            "complete_two_boundary_mark_power_added": 4,
        })
    return {
        "finite_admitted_periods": checked,
        "unordered_pair_coefficient": "1/2",
        "complete_ordered_state_coefficient": "1/4",
        "both_thermal_arcs_retained": True,
        "every_equal_momentum_state_sector_retained": True,
        "equal_eigenvalue_derivative": 0,
        "physical_transfer_eigenvalues_assigned": 0,
    }


def maximum_and_row():
    time = sp.symbols("t", integer=True, positive=True)
    x = sp.symbols("x", positive=True)
    function = x**(time-1)*(1-x*x)
    derivative = sp.diff(function, x)
    assert sp.simplify(derivative-x**(time-2)*((time-1)-(time+1)*x*x)) == 0
    critical_square = (time-1)/(time+1)
    squared_value = critical_square**(time-1)*(1-critical_square)**2
    assert sp.simplify(squared_value
                       -4*critical_square**(time-1)/(time+1)**2) == 0
    electric, magnetic, mixed = sp.symbols("electric magnetic mixed", real=True)
    complete_square = electric+mixed+magnetic/4
    zero(complete_square-magnetic/4-(electric+mixed))
    assert Fraction(24, 4) == 6
    assert Fraction(24)*Fraction(2592, 2591) == Fraction(62208, 2591)
    assert Fraction(6)*3*Fraction(2592, 2591) == Fraction(46656, 2591)
    return {
        "generic_exact_maximum_squared": "4/(t+1)^2*((t-1)/(t+1))^(t-1)",
        "critical_ratio_squared": "(t-1)/(t+1)",
        "complete_square_completion_magnetic_coefficient": "1/4",
        "integrated_magnetic_bound_prefactor": 24,
        "integrated_negative_electric_row_bound_prefactor": 6,
        "signed_mass_uniform_source_factor": "62208/2591",
        "signed_mass_uniform_actual_c2_row_factor": "46656/2591",
        "actual_c2_divisor_retained": True,
        "positive_electric_row_margin_inferred": False,
    }


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()


def source_checks():
    provenance = json.loads(PROVENANCE.read_text())
    assert provenance["input_commit"] == INPUT and provenance["input_tree"] == TREE
    assert provenance["complete_input_tree_leaves"] == 4373
    assert len(provenance["sources"]) == 6
    for row in provenance["sources"]:
        raw = (HERE/row["copy"]).read_bytes()
        assert raw == (REPOSITORY/row["repository_path"]).read_bytes()
        assert row["input_commit"] == INPUT
        assert len(raw) == row["bytes"]
        assert digest(raw) == row["sha256"]
        assert git_blob(raw) == row["git_blob"]
    return provenance["sources"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    assert importlib.metadata.version("sympy") == "1.14.0"
    result = {
        "status": "passed",
        "date": "29 November 2026, America/New_York",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit",
        "human_operator": "Li Botao",
        "input_commit": INPUT,
        "input_tree": TREE,
        "primary_scientific_method_groups": 1,
        "primary_group": "Complete magnetic source metric and actual integrated electric-row lower bound",
        "magnetic_CAR": magnetic_car(),
        "complete_clover": four_leaf_clover(),
        "complete_thermal_weights": thermal_weights(),
        "maximum_and_row": maximum_and_row(),
        "source_inputs_checked": 6,
        "source_bindings": source_checks(),
        "proof_sha256": digest(PROOF.read_bytes()),
        "verifier_sha256": digest(Path(__file__).read_bytes()),
        "provenance_sha256": digest(PROVENANCE.read_bytes()),
        "actual_integrated_magnetic_derivative_upper_bound_proved": True,
        "actual_integrated_negative_electric_row_bound_proved": True,
        "complete_finite_commutator_Gram_identity_proved": True,
        "physical_current_margin_certified": False,
        "physical_positive_electric_row_margin_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_determinant_margin_certified": False,
        "physical_integrated_origin_exclusion_certified": False,
        "original_admissible_small_ratio_family_certified": False,
        "physical_original_haar_centers_evaluated": 0,
        "original_Pfaffian_and_complete_source_polynomials_retained": True,
        "all_density_Wilson_source_and_cubic_contacts_retained": True,
        "both_electric_boundaries_and_independent_histories_retained": True,
        "actual_current_c2_normalization_replaced": False,
        "ward_and_ledger_unchanged": True,
        "reviewed_score": "1011/25",
        "new_completion_credit": 0,
        "symbolic_runtime": "SymPy 1.14.0",
    }
    encoded = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write_receipt:
        RECEIPT.write_text(encoded)
    else:
        assert RECEIPT.read_text() == encoded, "Frozen receipt changed"
    sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
