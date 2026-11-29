#!/usr/bin/env python3
"""Exact finite algebra/geometry checks; no Wilson integral is evaluated.

The two center replicas share one fixed outer field. The separate
two-history check deliberately keeps its two outer indices independent.
Default output is stdout. --output writes one requested receipt;
--check compares a prior receipt without changing it.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def add_axis(origin, axis, modulus=None):
    result = list(origin)
    result[axis] += 1
    if modulus is not None:
        result[axis] %= modulus
    return tuple(result)


def face(origin, axes, modulus=None):
    if modulus is not None:
        origin = tuple(value % modulus for value in origin)
    return tuple(origin), tuple(sorted(axes))


def face_edges(item, modulus=None):
    origin, (axis_a, axis_b) = item
    return {
        (origin, axis_a),
        (add_axis(origin, axis_b, modulus), axis_a),
        (origin, axis_b),
        (add_axis(origin, axis_a, modulus), axis_b),
    }


def cube_boundary(origin, modulus=None):
    result = set()
    for axes in combinations(range(3), 2):
        normal = next(axis for axis in range(3) if axis not in axes)
        result.add(face(origin, axes, modulus))
        result.add(face(add_axis(origin, normal, modulus), axes, modulus))
    return result


def mod_two_boundary(faces, modulus=None):
    result = set()
    for item in faces:
        result.symmetric_difference_update(face_edges(item, modulus))
    return result


def components(faces, modulus=None):
    edge_faces = defaultdict(set)
    for item in faces:
        for edge in face_edges(item, modulus):
            edge_faces[edge].add(item)
    unseen = set(faces)
    result = []
    while unseen:
        seed = min(unseen)
        part = {seed}
        frontier = [seed]
        unseen.remove(seed)
        while frontier:
            current = frontier.pop()
            for edge in face_edges(current, modulus):
                for adjacent in edge_faces[edge] & unseen:
                    unseen.remove(adjacent)
                    part.add(adjacent)
                    frontier.append(adjacent)
        result.append(frozenset(part))
    return result


def character(state, support):
    return -1 if len(state & support) % 2 else 1


def fraction_text(value):
    return str(Fraction(value))


def replica_checks():
    generators = [cube_boundary((index, 0, 0)) for index in range(4)]
    all_faces = set().union(*generators)
    states = []
    for mask in range(16):
        state = set()
        for index, generator in enumerate(generators):
            if mask & (1 << index):
                state.symmetric_difference_update(generator)
        states.append(frozenset(state))
    assert len(set(states)) == 16
    assert all(not mod_two_boundary(state) for state in states)

    # Every ratio is positive and rational. These are exact finite
    # Wilson-type center weights, without an outer probability claim.
    ratios = {item: Fraction(2 + index % 3)
              for index, item in enumerate(sorted(all_faces))}
    weights = []
    for state in states:
        weight = Fraction(1)
        for item, ratio in ratios.items():
            weight *= ratio ** (-1 if item in state else 1)
        weights.append(weight)
    partition = sum(weights)
    index_by_state = {state: index for index, state in enumerate(states)}
    cap_zero = face((0, 0, 0), (1, 2))
    cap_one = face((1, 0, 0), (1, 2))
    cap_three = face((3, 0, 0), (1, 2))
    cap_four = face((4, 0, 0), (1, 2))
    side_zero = face((0, 0, 0), (0, 2))
    cases = {
        "gauge_force_on_linked_source_3_1":
            ({cap_zero, cap_one, side_zero}, {cap_four}),
        "gauge_force_on_opposite_probe_2_2":
            ({cap_zero, cap_one}, {cap_three, cap_four}),
        "complete_center_blind_fermion_force_2_1":
            ({cap_zero, cap_one}, {cap_four}),
        "magnetic_or_complete_current_1_1":
            ({cap_zero}, {cap_four}),
    }
    all_good_pairs = 0
    all_bad_pairs = 0
    for name, (support_a, support_b) in cases.items():
        support_a, support_b = frozenset(support_a), frozenset(support_b)
        assert support_a <= all_faces and support_b <= all_faces
        values_a = [character(state, support_a) for state in states]
        values_b = [character(state, support_b) for state in states]
        mean_a = sum(weight * value for weight, value in zip(weights, values_a)) / partition
        mean_b = sum(weight * value for weight, value in zip(weights, values_b)) / partition
        mean_ab = sum(weight * first * second for weight, first, second
                      in zip(weights, values_a, values_b)) / partition
        replica_sum = Fraction(0)
        good_sum = Fraction(0)
        bad_mass = Fraction(0)
        root, other = ((support_a, support_b) if len(support_a) <= len(support_b)
                       else (support_b, support_a))
        assert len(root) <= 2
        for first, state_one in enumerate(states):
            for second, state_two in enumerate(states):
                difference = state_one ^ state_two
                parts = components(difference)
                # The fixture's separate components are also in the
                # generated boundary space. Thus they are exact.
                assert all(part in index_by_state for part in parts)
                assert all(not mod_two_boundary(part) for part in parts)
                selected = [part for part in parts if part & root]
                bad = any(part & other for part in selected)
                pair_weight = weights[first] * weights[second]
                integrand = ((values_a[first] - values_a[second]) *
                             (values_b[first] - values_b[second]))
                replica_sum += pair_weight * integrand
                if bad:
                    all_bad_pairs += 1
                    bad_mass += pair_weight
                    continue
                all_good_pairs += 1
                good_sum += pair_weight * integrand
                exchanged_faces = frozenset().union(*selected)
                swapped_one = state_one ^ exchanged_faces
                swapped_two = state_two ^ exchanged_faces
                first_after = index_by_state[swapped_one]
                second_after = index_by_state[swapped_two]
                assert weights[first_after] * weights[second_after] == pair_weight
                assert swapped_one ^ swapped_two == difference
                assert swapped_one ^ exchanged_faces == state_one
                assert swapped_two ^ exchanged_faces == state_two
                swapped_integrand = (
                    (values_a[first_after] - values_a[second_after]) *
                    (values_b[first_after] - values_b[second_after]))
                assert swapped_integrand == -integrand
        covariance = mean_ab - mean_a * mean_b
        assert covariance == replica_sum / (2 * partition**2)
        assert covariance != 0, name
        assert good_sum == 0
        assert abs(covariance) <= 2 * bad_mass / partition**2
    return {
        "fiber_states": len(states),
        "ordered_replica_pairs_per_character_case": len(states)**2,
        "character_cases": list(cases),
        "exact_covariance_identities": len(cases),
        "nonzero_covariances": len(cases),
        "good_pair_involutions": all_good_pairs,
        "bad_pairs_retained": all_bad_pairs,
        "all_good_pair_sums_exactly_zero": True,
        "conditional_probability_used_only_on_center_fiber": True,
    }


def joint_force_signed_outer_checks():
    # Two different outer fields carry their fixed signed cofactor
    # coefficients. No positive functional is assigned to that outer sum.
    signed_coefficients = [Fraction(1), Fraction(-2)]
    conditional_center_means = [Fraction(1, 3), Fraction(1, 2)]
    opposite_probe_mean = Fraction(2, 3)
    # Source and local force carry the same face character. The exact
    # joint factor is xi_f^2=1. Separating their averages is wrong.
    exact_joint = sum(signed_coefficients) * opposite_probe_mean
    incorrectly_separated = sum(
        coefficient * mean**2 * opposite_probe_mean
        for coefficient, mean in zip(signed_coefficients, conditional_center_means)
    )
    assert exact_joint == Fraction(-2, 3)
    assert incorrectly_separated == Fraction(-7, 27)
    assert exact_joint - incorrectly_separated == Fraction(-11, 27)
    assert sum(signed_coefficients) == -1

    second_rows = [Fraction(2, 3), Fraction(1, 4)]
    first_integral = sum(coefficient * value for coefficient, value
                         in zip(signed_coefficients, conditional_center_means))
    second_integral = sum(coefficient * value for coefficient, value
                          in zip(signed_coefficients, second_rows))
    independent_histories = sum(
        signed_coefficients[first] * signed_coefficients[second] *
        conditional_center_means[first] * second_rows[second]
        for first in range(2) for second in range(2)
    )
    single_history_replacement = sum(
        coefficient * first * second for coefficient, first, second
        in zip(signed_coefficients, conditional_center_means, second_rows)
    )
    assert independent_histories == first_integral * second_integral == Fraction(-1, 9)
    assert single_history_replacement == Fraction(-1, 36)
    return {
        "joint_local_force_and_source": fraction_text(exact_joint),
        "invalid_separate_local_means": fraction_text(incorrectly_separated),
        "nonzero_error_from_separating_local_force": fraction_text(exact_joint - incorrectly_separated),
        "signed_outer_weight_of_nonnegative_one": "-1",
        "two_independent_history_integral": fraction_text(independent_histories),
        "invalid_same_history_replacement": fraction_text(single_history_replacement),
        "two_physical_histories_distinct_from_center_replicas": True,
    }


def geometry_checks():
    cases = []
    for period in (36, 39):
        time = period // 3
        threshold = 4 * (time - 6)
        assert threshold == Fraction(4, 3) * period - 24
        assert period**2 >= threshold > 0
        for length in (time - 4, period - time - 4):
            surface = set()
            for layer in range(length):
                surface.symmetric_difference_update(cube_boundary((layer, 0, 0), period))
            assert not mod_two_boundary(surface, period)
            assert len(surface) == 4 * length + 2
            assert len(components(surface, period)) == 1
            assert len(surface) >= threshold
            cases.append({"period": period, "arc_length_between_bands": length,
                          "closed_prism_area": len(surface), "used_threshold": threshold})
        # Boundary of a periodic length-N solid square tube: exact,
        # closed and wrapping, with 4N faces. Wrapping is not synonymous
        # with nonzero two-cohomology.
        tube = set()
        for layer in range(period):
            tube.symmetric_difference_update(cube_boundary((layer, 0, 0), period))
        assert len(tube) == 4 * period
        assert not mod_two_boundary(tube, period)
        assert len(components(tube, period)) == 1
        # A coordinate torus sheet has one representative of every
        # coordinate two-cell and area N^2; its transverse period is 1.
        sheet = {face((time_coordinate, spatial_coordinate, 0), (0, 1), period)
                 for time_coordinate in range(period)
                 for spatial_coordinate in range(period)}
        assert len(sheet) == period**2
        assert not mod_two_boundary(sheet, period)
        transverse_period = sum(1 for origin, axes in sheet
                                if origin[0] == 0 and origin[1] == 0) % 2
        assert transverse_period == 1
    return {
        "physical_period_geometry_examples": [36, 39],
        "both_arc_prisms": cases,
        "exact_wrapping_tubes_verified": 2,
        "nonzero_period_sheets_with_N_squared_faces_verified": 2,
        "scope": "finite cubical geometry, not a gauge integral or an asymptotic estimate",
    }


def run():
    replica = replica_checks()
    signed = joint_force_signed_outer_checks()
    geometry = geometry_checks()
    assert 3 * 6220800 == 18662400
    assert Fraction(3, 2) * (165888 + 331776) == 746496
    assert 144 * 6220800 == 895795200
    assert Fraction(4) - Fraction(16, 3) == Fraction(-4, 3)
    assert Fraction(8) - Fraction(16, 3) == Fraction(8, 3)
    return {
        "schema": "connected-center-blocks-exact-checks-v1",
        "check_groups": 4,
        "groups": {
            "finite_multicharacter_covariance": replica,
            "component_exchange_cancellation": {
                "exact_good_pair_involutions": replica["good_pair_involutions"],
                "weight_preservation_and_sign_reversal": True,
                "bound_factor_from_half_replica_difference": 2,
                "maximum_root_faces_in_complete_force": 2,
                "combined_root_and_covariance_factor": 4,
            },
            "joint_local_force_signed_outer_and_independent_histories": signed,
            "dual_geometry_both_arcs_and_topology": geometry,
        },
        "rate_arithmetic_only": {
            "one_current_connection_rate": "-4/3",
            "two_current_absolute_comparison_rate": "8/3",
            "retained_two_N_triangle_rate": "-4/3",
            "retained_three_N_triangle_rate": "-4/3",
        },
        "physical_Wilson_integrals_evaluated": 0,
        "asymptotic_proof": "analytic note, not these finite checks",
        "score_changes": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    output_group = parser.add_mutually_exclusive_group()
    output_group.add_argument("--output", type=Path)
    output_group.add_argument("--check", type=Path)
    arguments = parser.parse_args()
    result = run()
    if arguments.check:
        expected = json.loads(arguments.check.read_text())
        if result != expected:
            raise SystemExit("exact finite check receipt mismatch")
        print(json.dumps({"check_groups": result["check_groups"], "receipt_matches": True,
                          "writes": 0, "physical_Wilson_integrals_evaluated": 0}, sort_keys=True))
        return
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if arguments.output:
        arguments.output.parent.mkdir(parents=True, exist_ok=True)
        arguments.output.write_text(text)
        print(json.dumps({"check_groups": result["check_groups"],
                          "output": str(arguments.output), "physical_Wilson_integrals_evaluated": 0}, sort_keys=True))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
