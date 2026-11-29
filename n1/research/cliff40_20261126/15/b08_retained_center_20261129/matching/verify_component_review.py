#!/usr/bin/env python3
"""Independent finite audits of the root and retained-block components.

The character fixture is not a physical lattice integration. The path
audit uses the original clover and native-rectangle paths without a
symbol or free-field replacement. General surface estimates remain
analytic statements reviewed in component_cross_review.md.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from pathlib import Path


def shifted(point: tuple[int, ...], axis: int, amount: int) -> tuple[int, ...]:
    result = list(point)
    result[axis] += amount
    return tuple(result)


def path_edges(steps: tuple[int, ...], start: tuple[int, ...] = (0, 0, 0, 0)):
    point = start
    edges = []
    for direction in steps:
        axis = abs(direction) - 1
        if direction > 0:
            edges.append((point, axis))
            point = shifted(point, axis, 1)
        else:
            point = shifted(point, axis, -1)
            edges.append((point, axis))
    assert point == start
    return edges


def mod_two(edges):
    return {edge for edge, count in Counter(edges).items() if count % 2}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent.parent

    states = list(product((0, 1), repeat=4))
    weights = [
        __import__("math").prod(i + 2 if bit else 1 for i, bit in enumerate(state))
        * (3 if state[0] == state[1] else 1)
        * (5 if sum(state) % 2 == 0 else 1)
        for state in states
    ]
    normalization = sum(weights)

    def character(state, support):
        return (-1) ** sum(state[index] for index in support)

    def mean(support):
        return Fraction(sum(w * character(s, support) for s, w in zip(states, weights)), normalization)

    character_checks = []
    for first, second in [((0, 1, 2), (3,)), ((0, 1), (2, 3)), ((0, 0, 1), (2, 3))]:
        covariance = mean(first + second) - mean(first) * mean(second)
        replica_expression = Fraction(sum(
            weights[i] * weights[j]
            * (character(states[i], first) - character(states[j], first))
            * (character(states[i], second) - character(states[j], second))
            for i in range(len(states)) for j in range(len(states))
        ), 2 * normalization**2)
        assert covariance == replica_expression
        character_checks.append({
            "degrees_before_mod_two": [len(first), len(second)],
            "covariance": str(covariance),
            "replica_expression": str(replica_expression),
        })
    assert mean((0, 0, 1)) == mean((1,))
    joint_local_mean = mean((0, 1, 2))
    incorrectly_split_mean = mean((0,)) * mean((1,)) * mean((2,))
    assert joint_local_mean != incorrectly_split_mean

    clovers = []
    for mu, nu in combinations(range(1, 5), 2):
        clovers.extend([
            (mu, nu, -mu, -nu),
            (nu, -mu, -nu, mu),
            (-mu, -nu, mu, nu),
            (-nu, mu, nu, -mu),
        ])
    native = []
    native_boundary_checks = []
    for spatial_direction in range(2, 5):
        for orientation in (1, -1):
            steps = (-1, orientation * spatial_direction, 1, 1, -orientation * spatial_direction, -1)
            edges = path_edges(steps)
            assert len(set(edges)) == 6
            lower = (-1, 0, 0, 0)
            if orientation == -1:
                lower = shifted(lower, spatial_direction - 1, -1)
            upper = shifted(lower, 0, 1)
            square = (1, spatial_direction, -1, -spatial_direction)
            expected = mod_two(path_edges(square, lower) + path_edges(square, upper))
            assert mod_two(edges) == expected
            native.append(steps)
            native_boundary_checks.append({
                "spatial_direction": spatial_direction - 1,
                "orientation": orientation,
                "two_plaquette_character": True,
            })

    largest_twice_dual_extent = 0
    incident_visits = 0
    for steps in clovers + native:
        for base, axis in path_edges(steps):
            faces = []
            for other_axis in range(4):
                if other_axis == axis:
                    continue
                for side in (0, -1):
                    anchor = shifted(base, other_axis, side)
                    planes = tuple(sorted((axis, other_axis)))
                    faces.append((anchor, planes))
                    if 0 in planes:
                        twice_endpoints = (2 * anchor[0] + 1,)
                    else:
                        twice_endpoints = (2 * anchor[0] - 1, 2 * anchor[0] + 1)
                    largest_twice_dual_extent = max(largest_twice_dual_extent, *(abs(x) for x in twice_endpoints))
                    assert all(abs(x) <= 4 for x in twice_endpoints)
                    incident_visits += 1
            assert len(faces) == len(set(faces)) == 6
    assert len(clovers) == 24 and len(native) == 6
    assert largest_twice_dual_extent == 3
    assert 4 * (16 * 144 * 144) == 1327104

    reviewed_paths = [
        "center/same_mass_margins.md",
        "retained/connected_center_block_comparison.md",
        "retained/verify_connected_center_blocks.py",
        "retained/connected_center_block_checks.json",
    ]
    bindings = [{
        "path": relative,
        "bytes": len((packet / relative).read_bytes()),
        "sha256": hashlib.sha256((packet / relative).read_bytes()).hexdigest(),
    } for relative in reviewed_paths]
    receipt = {
        "reviewer": "/root/center_source_match",
        "reviewed_components": bindings,
        "groups": [
            {
                "name": "complete_character_conditional_replica_identity",
                "passed": True,
                "fixtures": character_checks,
                "joint_local_mean": str(joint_local_mean),
                "invalid_product_of_one_face_means": str(incorrectly_split_mean),
                "scope": "Exact finite positive conditional-law fixture; no physical or asymptotic inference.",
            },
            {
                "name": "native_path_center_characters_and_full_force_support",
                "passed": True,
                "clover_paths": len(clovers),
                "native_paths": len(native),
                "native_boundary_checks": native_boundary_checks,
                "incident_force_face_visits": incident_visits,
                "largest_twice_dual_time_extent": largest_twice_dual_extent,
                "declared_twice_support_radius": 4,
                "scope": "All original clover planes/leaves, both native orientations and six incident force plaquettes per path link.",
            },
        ],
        "passed": True,
        "physical_integral_evaluated": False,
        "new_scoring_credit": 0,
    }
    output = args.output or Path(__file__).with_name("component_review_checks.json")
    serialized = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.check:
        assert output.read_text() == serialized
    else:
        output.write_text(serialized)
    print(json.dumps({"passed": True, "component_review_groups": 2, "read_only_replay": args.check}, sort_keys=True))


if __name__ == "__main__":
    main()
