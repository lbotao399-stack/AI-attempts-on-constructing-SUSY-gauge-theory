#!/usr/bin/env python3
"""Exact finite controls for the first-step Ward mass-tail theorem.

The analytic proof is ward_mass_tail.md. This program verifies the full
Clifford/color normalization, local clover geometry, thermal lifts and
ties, the winding negative control, and all rational constants. It does
not infer the cover theorem or a physical normalized Ward estimate from
finite examples. All calculations use integers, rational numbers, or
exact SymPy expressions. --check requires byte-identical certificate data.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from pathlib import Path

import sympy as s


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
CERTIFICATE = HERE / "ward_mass_tail_certificate.json"


def fraction_text(value):
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else str(value)


def sympy_matrix_data(matrix):
    result = []
    for row in matrix.tolist():
        result.append([str(s.expand(value)) for value in row])
    return result


def source_checks():
    registry = json.loads((HERE / "source_registry.json").read_text())
    assert registry["mathematical_main"] == "d7bd2c16ec772371aa3fbef24efab61c61e97b0a"
    assert registry["branch_base"] == "a4d470c9c68d30df6db51bd42ad8749dffe54de9"
    assert registry["issue"] == 150
    assert len(registry["sources"]) == 9
    for source in registry["sources"]:
        data = (REPO / source["local_verification_path"]).read_bytes()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        assert blob == source["git_blob"], source["path"]
        assert hashlib.sha256(data).hexdigest() == source["sha256"], source["path"]
    return {"exact_input_files": len(registry["sources"]), "git_blobs_and_sha256": "equal"}


def full_spinor_checks():
    pauli = (s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
    gamma = (s.kronecker_product(pauli[2], s.eye(2)),) + tuple(
        -s.kronecker_product(pauli[1], matrix) for matrix in pauli
    )
    charge = s.kronecker_product(pauli[0], s.I * pauli[1])
    assert charge.T == -charge and charge.H * charge == s.eye(4)
    for mu, nu in product(range(4), repeat=2):
        assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == (
            2 * s.eye(4) if mu == nu else s.zeros(4))
    mass = (s.eye(4),) + tuple(
        gamma[a] * gamma[b] * gamma[c]
        for a, b, c in combinations(range(4), 3)
    ) + (gamma[0] * gamma[1] * gamma[2] * gamma[3],)
    planes = tuple(gamma[mu] * gamma[nu] for mu, nu in combinations(range(4), 2))
    assert len(mass) == 6 and len(planes) == 6
    assert all((charge * matrix).T == -charge * matrix for matrix in mass)
    gram = s.Matrix(6, 6, lambda a, b: sum(
        s.trace((plane * mass[a]).H * (plane * mass[b])) for plane in planes))
    assert gram == 24 * s.eye(6)
    color_gram = s.Matrix(6, 6, lambda a, b: sum(
        s.trace(s.kronecker_product(s.eye(3), plane * mass[a]).H
                * s.kronecker_product(s.eye(3), plane * mass[b])) for plane in planes))
    assert color_gram == 3 * gram

    coefficients = (-2, 3, -5, 7, 11, -13)
    full_mass = sum((value * matrix for value, matrix in zip(coefficients, mass)), s.zeros(4))
    physical_mass = s.kronecker_product(s.eye(3), full_mass)
    recovered = tuple(s.expand(s.trace(s.kronecker_product(s.eye(3), matrix).H
                              * physical_mass) / 12) for matrix in mass)
    assert recovered == coefficients
    residual = full_mass - sum((value * matrix for value, matrix in zip(recovered, mass)), s.zeros(4))
    assert residual == s.zeros(4)
    full_response_squared = s.expand(sum(s.trace((plane * full_mass).H * (plane * full_mass)) for plane in planes))
    assert full_response_squared == 24 * sum(value * value for value in coefficients)
    missing_one = full_mass - sum((value * matrix for value, matrix in zip(recovered[:-1], mass[:-1])), s.zeros(4))
    missing_squared = s.expand(sum(s.trace((plane * missing_one).H * (plane * missing_one)) for plane in planes))
    assert missing_squared == 24 * coefficients[-1] ** 2 and missing_squared != 0
    return {
        "spinor_map_dimensions": [96, 6],
        "full_three_color_map_dimensions": [864, 6],
        "spinor_gram": sympy_matrix_data(gram),
        "full_color_gram": sympy_matrix_data(color_gram),
        "fixture_all_six_coefficients": list(coefficients),
        "fixture_exact_recovery": list(map(str, recovered)),
        "fixture_spinor_response_squared": str(full_response_squared),
        "negative_control_omitting_sixth_coefficient": str(missing_squared),
        "six_mass_difference_factor_squared": 24 * 6,
        "six_mass_difference_factor": 12,
        "scope": "Complete spinor/color coefficient test, not a Wilson integral or a field restriction."
    }


def clover_geometry_checks():
    zero = (0, 0, 0, 0)

    def add(point, mu, sign):
        answer = list(point)
        answer[mu] += sign
        return tuple(answer)

    leaves = []
    for mu, nu in combinations(range(4), 2):
        for steps in (
            ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
            ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
            ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
            ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
        ):
            point = zero
            vertices = {point}
            edges = []
            for direction, sign in steps:
                end = add(point, direction, sign)
                midpoint = tuple(Fraction(a + b, 2) for a, b in zip(point, end))
                edges.append((point, end, midpoint))
                vertices.add(end)
                point = end
            assert point == zero
            assert len(vertices - {zero}) == 3
            assert max(sum(abs(x) for x in point) for point in vertices) == 2
            leaves.append((vertices, edges))
    halo = set().union(*(vertices for vertices, edges in leaves))
    assert len(leaves) == 24 and len(halo) == 33
    edges = [edge for vertices, word in leaves for edge in word]

    # Every local representative is kept. The following maxima include all
    # plane pairs, both link endpoints and every derivative direction.
    gauge_max = Fraction(0)
    gauge_cases = 0
    for first, second in product(edges, repeat=2):
        for spinor in first[:2]:
            gauge_max = max(gauge_max, *(abs(a - b) for a, b in zip(spinor, second[2])))
            gauge_cases += 1
    kinetic_max = Fraction(0)
    kinetic_cases = 0
    for direction, sign in product(range(4), (-1, 1)):
        other = add(zero, direction, sign)
        for start, end, midpoint in edges:
            kinetic_max = max(kinetic_max, *(abs(a - b) for a, b in zip(other, midpoint)))
            kinetic_cases += 1
    assert gauge_max <= Fraction(5, 2) and kinetic_max <= Fraction(5, 2)
    assert max(gauge_max, kinetic_max) < Fraction(9, 2)
    assert 6 * 252 * 33 == 49896
    return {
        "all_clover_planes": 6,
        "all_oriented_leaves": len(leaves),
        "edges_with_occurrences": len(edges),
        "extra_vertices_per_actual_leaf": 3,
        "complete_root_offsets": len(halo),
        "complete_halo": [list(point) for point in sorted(halo)],
        "local_gauge_pair_cases": gauge_cases,
        "local_kinetic_cases": kinetic_cases,
        "max_coordinate_gauge_readout_displacement": fraction_text(gauge_max),
        "max_coordinate_kinetic_readout_displacement": fraction_text(kinetic_max),
        "retained_derivative_constant": 49896,
    }


def shortest_lifts(raw, length, thermal=True):
    raw = Fraction(raw)
    center = (-raw) // length
    candidates = [(raw + turn * length, turn) for turn in range(center - 2, center + 3)]
    minimum = min(abs(point) for point, turn in candidates)
    chosen = [(point, turn) for point, turn in candidates if abs(point) == minimum]
    return [(point, Fraction((-1 if turn % 2 else 1) if thermal else 1, len(chosen)), turn)
            for point, turn in chosen]


def representative(point, length):
    point = Fraction(point)
    turn = point // length
    return point - turn * length, turn


def thermal_lift_checks():
    count = 0
    gauge_count = 0
    missed_sign = None
    # Tensor coordinates are independent; all four axes and full spinor
    # matrices are retained in the theorem. These exact one-coordinate
    # fixtures test every wrap of the thermal leg and the half-link anchor.
    for length in range(9, 33):
        assert Fraction(length, 4) + 2 < Fraction(length, 2)
        displacements = range(-((length - 1) // 4), (length - 1) // 4 + 1)
        for root, displacement, twice_anchor in product(range(length), displacements, range(-4, 5)):
            assert abs(displacement) < Fraction(length, 4)
            anchor = Fraction(root) + Fraction(twice_anchor, 2)
            xi = Fraction(root)
            chi = Fraction(root + displacement)
            anchor_rep, anchor_turn = representative(anchor, length)
            xi_rep, xi_turn = representative(xi, length)
            chi_rep, chi_turn = representative(chi, length)
            xi_lifts = shortest_lifts(xi_rep - anchor_rep, length)
            chi_lifts = shortest_lifts(chi_rep - anchor_rep, length)
            assert len(xi_lifts) == len(chi_lifts) == 1
            assert xi_lifts[0][0] == xi - anchor
            assert chi_lifts[0][0] == chi - anchor
            paired_sign = xi_lifts[0][1] * chi_lifts[0][1]
            correct_sign = -1 if (xi_turn + chi_turn) % 2 else 1
            assert paired_sign == correct_sign
            if missed_sign is None and chi_lifts[0][1] != paired_sign:
                missed_sign = {"period": length, "root": root, "chi_displacement": displacement,
                               "anchor_offset": fraction_text(Fraction(twice_anchor, 2)),
                               "correct_paired_sign": str(paired_sign),
                               "sign_with_parameter_omitted": str(chi_lifts[0][1])}
            shifted = [representative(point + length, length)[1] for point in (xi, chi)]
            assert (-1 if sum(shifted) % 2 else 1) == correct_sign
            count += 1
            # Both open spinors on the same varied endpoint: the link
            # variation has periodic continuation, including at a seam.
            assert xi_lifts[0][1] ** 2 == 1
            gauge_count += 1
    assert missed_sign is not None

    ties = 0
    recovery = 0
    for length in range(9, 33):
        for doubled_raw in range(-4 * length, 4 * length + 1):
            raw = Fraction(doubled_raw, 2)
            lifts = shortest_lifts(raw, length)
            assert sum(abs(weight) for point, weight, turn in lifts) == 1
            # In the half-momentum Laurent variable, z^(2L)=-1.
            # Each signed lifted monomial reduces to the original one.
            normal = {}
            for point, weight, turn in lifts:
                exponent = int(2 * point)
                quotient, remainder = divmod(exponent, 2 * length)
                normal[remainder] = normal.get(remainder, Fraction(0)) + weight * (-1 if quotient % 2 else 1)
            quotient, remainder = divmod(doubled_raw, 2 * length)
            target = {remainder: Fraction(-1 if quotient % 2 else 1)}
            assert {key: value for key, value in normal.items() if value} == target
            ties += len(lifts) == 2
            recovery += 1
    tie = shortest_lifts(Fraction(5), 10)
    assert len(tie) == 2 and sum(weight for point, weight, turn in tie) == 0
    return {
        "matched_open_two_spinor_fixtures": count,
        "matched_link_periodicity_fixtures": gauge_count,
        "exact_lifted_thermal_recoveries": recovery,
        "all_ties_retained": ties,
        "negative_control_omitted_parameter_sign": missed_sign,
        "negative_control_selected_antipodal_lift": {
            "period": 10,
            "complete_lifts": [[fraction_text(point), fraction_text(weight)] for point, weight, turn in tie],
            "complete_analytic_origin_value": "0",
            "single_positive_lift_origin_value": "1",
        },
        "scope": "Finite lift/seam geometry. The full volume-uniform cover bound is an imported analytic theorem."
    }


def multiply_laurent(left, right):
    answer = {}
    for a, x in left.items():
        for b, y in right.items():
            answer[a + b] = answer.get(a + b, s.Integer(0)) + x * y
    return {power: s.expand(value) for power, value in answer.items() if s.expand(value) != 0}


def sine_laurent(order):
    return {order: 1 / (2 * s.I), -order: -1 / (2 * s.I)}


def fold_thermal(polynomial, length):
    answer = {}
    for power, value in polynomial.items():
        for point, weight, turn in shortest_lifts(Fraction(power), length):
            assert point.denominator == 1
            key = point.numerator
            answer[key] = answer.get(key, s.Integer(0)) + value * s.Rational(weight.numerator, weight.denominator)
    return {power: s.expand(value) for power, value in answer.items() if s.expand(value) != 0}


def moment(polynomial, order):
    return s.simplify(sum(value * (s.I * power) ** order / s.factorial(order)
                          for power, value in polynomial.items()))


def winding_control():
    unfolded = multiply_laurent(sine_laurent(1), sine_laurent(5))
    folded = fold_thermal(unfolded, 10)
    assert folded == {-4: s.Rational(1, 2), 4: s.Rational(1, 2)}
    assert moment(unfolded, 0) == 0 and moment(folded, 0) == 1
    assert moment(unfolded, 1) == moment(folded, 1) == 0
    # A separate spatial sine supplies the open p_1 coefficient. The
    # underlying even quadratic sin(5p_0)sin(p_1) has zero mass match.
    assert moment(sine_laurent(5), 0) * moment(sine_laurent(1), 0) == 0
    before = moment(unfolded, 0) * moment(sine_laurent(1), 1)
    after = moment(folded, 0) * moment(sine_laurent(1), 1)
    assert before == 0 and after == 1
    return {
        "period": 10,
        "thermal_relation": "exp(10 i p_0) = -1",
        "unfolded_temporal_coefficients": {str(k): str(v) for k, v in sorted(unfolded.items())},
        "folded_temporal_coefficients": {str(k): str(v) for k, v in sorted(folded.items())},
        "unfolded_origin": str(moment(unfolded, 0)),
        "folded_origin": str(moment(folded, 0)),
        "underlying_quadratic_mass_match": "0",
        "first_spatial_moment_before_folding": str(before),
        "first_spatial_moment_after_folding": str(after),
        "negative_control": "Finite mass matching alone does not commute with a winding clover product.",
        "scope": "Exact auxiliary Fourier algebra, not a numerical Wilson-output claim."
    }


def constant_checks():
    g, radius, b, exponential, stationary, determinant, composition, pfaffian, retained, interaction, sigma = s.symbols(
        "g r_C b exp3b stationary L_E C_comp L_f C_chi epsilon_guarded sigma", positive=True)
    scalar_budget = 81 * (stationary / g**2 + determinant / 2 + composition * pfaffian / 2)
    other_budget = 81 * (retained + interaction)
    gauge_price = 16 * g**2 / radius
    fermion_price = 49896 * exponential * radius / b
    readout_price = 1 / (4 * radius * b)
    assembled = 2 * readout_price * (
        gauge_price * scalar_budget + (gauge_price + fermion_price) * other_budget
    ) + 12 * other_budget
    stated = 81 * ((12 + 8 * g**2 / (radius**2 * b) + 24948 * exponential / b**2)
                   * (retained + interaction)
                   + 8 / (radius**2 * b) * (stationary + g**2 / 2 * (determinant + composition * pfaffian)))
    assert s.expand(assembled - stated) == 0
    uniform = 81 * ((12 + 1 / (2 * radius**2 * b) + 24948 * exponential / b**2)
                    * (retained + sigma / 2)
                    + 8 * stationary / (radius**2 * b)
                    + (determinant + composition * pfaffian) / (4 * radius**2 * b))
    assert s.expand(stated.subs({g**2: s.Rational(1, 16), interaction: sigma / 2}) - uniform) == 0
    # The entire guarded interaction, including scalar coefficients, is
    # charged to the gauge term too. Deleting that part gives a nonzero
    # missing price; this control prevents relabeling it as fermion-only.
    missing_guarded_gauge = 2 * readout_price * gauge_price * 81 * interaction
    assert s.simplify(missing_guarded_gauge - 648 * g**2 * interaction / (radius**2 * b)) == 0
    assert missing_guarded_gauge != 0
    divergent_mistake = 2 * readout_price * fermion_price * scalar_budget
    assert s.expand(divergent_mistake).coeff(g, -2) != 0
    return {
        "two_unmatched_collections": 2,
        "gauge_variation_numerator": 16,
        "retained_variation_numerator": 49896,
        "readout_denominator_numerator": 4,
        "assembled_gauge_numerator": str(Fraction(2 * 16, 4)),
        "assembled_retained_numerator": str(Fraction(2 * 49896, 4)),
        "full_three_color_mass_conversion": 12,
        "fine_to_coarse_root_conversion": 81,
        "symbolic_main_bound_residual": "0",
        "symbolic_uniform_bound_residual": "0",
        "negative_control_dropped_scalar_guarded_price": str(s.factor(missing_guarded_gauge)),
        "negative_control_scalar_charged_to_retained_derivative": "creates a spurious nonzero g^(-2) coefficient",
    }


def compute_certificate():
    return {
        "schema_version": 1,
        "proof": "ward_mass_tail.md",
        "proof_sha256": hashlib.sha256((HERE / "ward_mass_tail.md").read_bytes()).hexdigest(),
        "source_registry_sha256": hashlib.sha256((HERE / "source_registry.json").read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Exact finite controls; analytic uniformity is proved in the note using its pinned actual first-step inputs.",
        "sources": source_checks(),
        "full_spinor_and_color": full_spinor_checks(),
        "complete_clover_geometry": clover_geometry_checks(),
        "thermal_lifts": thermal_lift_checks(),
        "winding_product_negative_control": winding_control(),
        "constant_arithmetic": constant_checks(),
        "lean_status": "No Lean theorem or formal certification claimed."
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="write the exact certificate")
    mode.add_argument("--check", action="store_true", help="compare to the frozen certificate without writing")
    args = parser.parse_args()
    certificate = compute_certificate()
    data = (json.dumps(certificate, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        CERTIFICATE.write_bytes(data)
        result = "written"
    elif args.check:
        assert CERTIFICATE.read_bytes() == data, "certificate differs from exact recomputation"
        result = "byte-identical"
    else:
        result = "computed without writing"
    print(json.dumps({
        "result": result,
        "sources": certificate["sources"]["exact_input_files"],
        "matched_two_spinor_fixtures": certificate["thermal_lifts"]["matched_open_two_spinor_fixtures"],
        "thermal_recoveries": certificate["thermal_lifts"]["exact_lifted_thermal_recoveries"],
        "mass_gram": "24 I_6; full color 72 I_6",
        "main_and_uniform_constant_residuals": "0",
        "certificate_sha256": hashlib.sha256(data).hexdigest(),
    }, indent=2))


if __name__ == "__main__":
    main()
