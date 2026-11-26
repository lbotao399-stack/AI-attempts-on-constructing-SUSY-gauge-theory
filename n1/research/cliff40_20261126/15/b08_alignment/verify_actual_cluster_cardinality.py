#!/usr/bin/env python3
"""Exact finite checks for the actual connected-cover component estimate.

This is a combinatorial verifier, not a numerical evaluation of the full
compact integral or its enormous whitening constants. All comparisons use
integers or fractions. The parameter is vartheta=4*log(9/8); the integral
bound 1/9 <= log(9/8) <= 1/8 supplies rigorous rational certificates.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import factorial
from pathlib import Path


SOURCE_PINS = {
    "replica_swap_percolation.md": {
        "path": "n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md",
        "git_blob": "c9db9cd7a42cb2d58c61f27532d07cdc54209645",
        "sha256": "dc06bfc5fb18f585ac1f11a6d6fb1068efd9266649466468d5a9ffe38a5df94f",
    },
    "finite_range_whitening_and_actual_law.md": {
        "path": "n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md",
        "git_blob": "6acfb3b93f7eb81027cc1a3a44627203b7ce51e5",
        "sha256": "70bba6c9aa3f18159a47a8456a1dbdd7e212521ed2d48c4017907775761b086a",
    },
    "global_compact_inverse_logarithm.md": {
        "path": "n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md",
        "git_blob": "26922ad399eb3af3e6b6218646b56d5688234a32",
        "sha256": "872f705e8708da0e433f3998a4784864b30c91e9ec428e243b204ce0b4c47a20",
    },
}


def rational(value: Fraction | int) -> str:
    return str(Fraction(value))


def verify_sources(source_dir: Path) -> list[dict]:
    records = []
    for filename, expected in SOURCE_PINS.items():
        content = (source_dir / filename).read_bytes()
        actual = {
            "git_blob": hashlib.sha1(
                b"blob " + str(len(content)).encode("ascii") + b"\0" + content
            ).hexdigest(),
            "sha256": hashlib.sha256(content).hexdigest(),
        }
        assert all(actual[key] == expected[key] for key in actual), (filename, actual, expected)
        records.append({"file": filename, "path": expected["path"], "bytes": len(content), **actual})
    return records


def product(values):
    result = Fraction(1)
    for value in values:
        result *= value
    return result


def independent_distribution(weights):
    law = {}
    for mask in range(1 << len(weights)):
        law[mask] = product(
            weight if mask & (1 << label) else 1 - weight
            for label, weight in enumerate(weights)
        )
    assert sum(law.values()) == 1
    return law


def mutually_exclusive_bad_distribution(weights, bad_count):
    """Bad labels are exclusive, and all remaining labels are independent."""
    assert sum(weights[:bad_count]) <= 1
    bad_states = [(0, 1 - sum(weights[:bad_count]))]
    bad_states.extend((1 << label, weights[label]) for label in range(bad_count))
    uniform_law = independent_distribution(weights[bad_count:])
    law = {}
    for bad_mask, probability in bad_states:
        for uniform_mask, uniform_probability in uniform_law.items():
            law[bad_mask | (uniform_mask << bad_count)] = (
                probability * uniform_probability
            )
    assert sum(law.values()) == 1
    return law


def verify_joint_occurrences(weights, law):
    checked = 0
    for family in range(1 << len(weights)):
        actual = sum(p for mask, p in law.items() if mask & family == family)
        bound = product(
            weight for label, weight in enumerate(weights) if family & (1 << label)
        )
        assert actual <= bound, (family, actual, bound)
        checked += 1
    return checked


def component(root, supports, active_mask):
    vertices = {root}
    while True:
        before = len(vertices)
        for label, support in enumerate(supports):
            if active_mask & (1 << label) and vertices.intersection(support):
                vertices.update(support)
        if len(vertices) == before:
            return tuple(sorted(vertices))


def canonical_witness(root, supports, active_mask):
    """Selected labels are distinct and every retained edge adds a vertex."""
    discovered = {root}
    labels = []
    while True:
        eligible = [
            label
            for label, support in enumerate(supports)
            if active_mask & (1 << label)
            and discovered.intersection(support)
            and set(support) - discovered
        ]
        if not eligible:
            break
        label = min(eligible)
        labels.append(label)
        discovered.update(supports[label])
    assert len(labels) == len(set(labels))
    assert tuple(sorted(discovered)) == component(root, supports, active_mask)
    return tuple(labels)


def incidence_encoding(root, labels, supports):
    """Construct the proof's tree, retaining repeated vertex occurrences."""
    first_occurrence = {root: 0}
    vertex_types = [root]
    tree_edges = []
    remaining = set(labels)
    while remaining:
        eligible = [
            label for label in remaining
            if set(supports[label]).intersection(first_occurrence)
        ]
        assert eligible
        label = min(eligible)
        parent_type = min(set(supports[label]).intersection(first_occurrence))
        parent_occurrence = first_occurrence[parent_type]
        child_occurrences = []
        for vertex in sorted(supports[label]):
            if vertex == parent_type:
                continue
            occurrence = len(vertex_types)
            vertex_types.append(vertex)
            child_occurrences.append(occurrence)
            first_occurrence.setdefault(vertex, occurrence)
        tree_edges.append((parent_occurrence, label, tuple(child_occurrences)))
        remaining.remove(label)
    recovered = {label for _, label, _ in tree_edges}
    assert recovered == set(labels)
    all_child_occurrences = [child for _, _, children in tree_edges for child in children]
    assert sorted(all_child_occurrences) == list(range(1, len(vertex_types)))
    assert len(vertex_types) >= len(first_occurrence)
    for vertex in range(len(vertex_types)):
        outgoing = [label for parent, label, _ in tree_edges if parent == vertex]
        assert len(outgoing) == len(set(outgoing))
    return tuple(vertex_types), tuple(tree_edges)


def graph_distances(vertex_count, graph_edges):
    distances = [[vertex_count + 1] * vertex_count for _ in range(vertex_count)]
    for i in range(vertex_count):
        distances[i][i] = 0
    for i, j in graph_edges:
        distances[i][j] = distances[j][i] = 1
    for k in range(vertex_count):
        for i in range(vertex_count):
            for j in range(vertex_count):
                distances[i][j] = min(
                    distances[i][j], distances[i][k] + distances[k][j]
                )
    assert all(value <= vertex_count for row in distances for value in row)
    return tuple(tuple(row) for row in distances)


def induced_connected(vertices, graph_edges):
    vertices = set(vertices)
    reached = {min(vertices)}
    while True:
        before = len(reached)
        for i, j in graph_edges:
            if i in vertices and j in vertices and (i in reached or j in reached):
                reached.update((i, j))
        if len(reached) == before:
            return reached == vertices


@lru_cache(maxsize=None)
def mst_length(marked_vertices, distances):
    # Duplicate marked occurrences add zero-length edges, so distinct vertices suffice.
    vertices = sorted(set(marked_vertices))
    if len(vertices) <= 1:
        return 0
    selected = {vertices[0]}
    length = 0
    while len(selected) < len(vertices):
        edge = min(
            (distances[i][j], j)
            for i in selected for j in vertices if j not in selected
        )
        length += edge[0]
        selected.add(edge[1])
    return length


def verify_case(name, vertex_count, graph_edges, supports, weights, law):
    assert len(supports) == len(weights)
    assert all(induced_connected(support, graph_edges) for support in supports)
    z = Fraction(9, 8)
    # vartheta=4 log(z), with 4/9 <= vartheta <= 1/2.
    # Hence exp(2 vartheta |X|)=z^(8|X|), exactly.
    row_sums = [
        sum(weight * z ** (8 * len(support))
            for support, weight in zip(supports, weights) if root in support)
        for root in range(vertex_count)
    ]
    assert max(row_sums) <= Fraction(4, 9)
    joint_checks = verify_joint_occurrences(weights, law)
    distances = graph_distances(vertex_count, graph_edges)
    witness_checks = 0
    moment_values = []
    mark_sums = []
    pointwise_checks = 0
    geometry_checks = 0
    for root in range(vertex_count):
        component_law = defaultdict(Fraction)
        selected_families = {}
        for active_mask, probability in law.items():
            vertices = component(root, supports, active_mask)
            assert induced_connected(vertices, graph_edges)
            component_law[vertices] += probability
            labels = canonical_witness(root, supports, active_mask)
            encoding = incidence_encoding(root, labels, supports)
            # Identical encodings must identify an identical retained family.
            if encoding in selected_families:
                assert selected_families[encoding] == set(labels)
            selected_families[encoding] = set(labels)
            witness_checks += 1
        moment = sum(probability * z ** (4 * len(vertices))
                     for vertices, probability in component_law.items())
        assert moment <= z ** 8
        moment_values.append(rational(moment))
        for n in range(1, 5):
            total = Fraction(0)
            for other_marks in itertools.product(range(vertex_count), repeat=n - 1):
                marks = (root,) + other_marks
                marked_set = set(marks)
                length = mst_length(tuple(sorted(marked_set)), distances)
                connection_probability = sum(
                    probability for vertices, probability in component_law.items()
                    if marked_set.issubset(vertices)
                )
                total += z ** length * connection_probability
                # exp(vartheta) exp(-vartheta*length/2), exactly.
                assert connection_probability <= z ** (4 - 2 * length)
                pointwise_checks += 1
                for vertices in component_law:
                    if marked_set.issubset(vertices):
                        assert length <= 2 * (len(vertices) - 1)
                        geometry_checks += 1
            # A stricter rational bound than the theorem: 2/vartheta >= 4,
            # so z^6 * (n-1)! * 4^(n-1) <= the theorem's right side.
            rational_lower_bound_for_theorem_rhs = (
                z ** 6 * factorial(n - 1) * 4 ** (n - 1)
            )
            assert total <= rational_lower_bound_for_theorem_rhs
            mark_sums.append({
                "root": root,
                "n": n,
                "exact_sum": rational(total),
                "stricter_rational_bound": rational(rational_lower_bound_for_theorem_rhs),
            })
    return {
        "name": name,
        "vertices": vertex_count,
        "labeled_supports": len(supports),
        "probability_states": len(law),
        "joint_occurrence_checks": joint_checks,
        "witness_encoding_checks": witness_checks,
        "pointwise_connection_checks": pointwise_checks,
        "connected_geometry_checks": geometry_checks,
        "maximum_row_sum": rational(max(row_sums)),
        "rational_sufficient_threshold": "4/9",
        "component_moments": moment_values,
        "component_moment_bound": rational(z ** 8),
        "all_mark_sums": mark_sums,
    }


def negative_controls():
    z = Fraction(9, 8)
    p = Fraction(1, 100)
    vertices = 60
    single_marginal_row_sum = 2 * p * z ** 16
    assert single_marginal_row_sum <= Fraction(4, 9)
    moment = (1 - p) * z ** 4 + p * z ** (4 * vertices)
    assert moment > z ** 8
    assert p > p * p
    # Three leaves of the unit star require four metric tree edges.
    star = graph_distances(4, ((0, 1), (0, 2), (0, 3)))
    leaf_tree_length = mst_length((1, 2, 3), star)
    assert leaf_tree_length == 4
    assert leaf_tree_length > 4 - 1
    # Conditional bad probability need not be <= its activity weight.
    exclusive_weight = Fraction(1, 4096)
    conditional = exclusive_weight / (1 - exclusive_weight)
    assert conditional > exclusive_weight
    return {
        "single_marginals_are_insufficient": {
            "construction": "All 59 path edges are active together with probability 1/100.",
            "vertices": vertices,
            "single_marginal_row_sum": rational(single_marginal_row_sum),
            "two_label_joint_probability": rational(p),
            "invalid_product_upper_bound": rational(p * p),
            "component_moment": rational(moment),
            "violated_moment_bound": rational(z ** 8),
        },
        "tree_factor_one_is_false": {
            "unit_star_vertices": 4,
            "three_leaf_metric_tree_length": leaf_tree_length,
            "connected_cover_edges": 3,
        },
        "conditional_domination_is_not_used": {
            "exclusive_bad_weight": rational(exclusive_weight),
            "conditional_probability_given_other_bad_absent": rational(conditional),
        },
    }


def verify_many_replica_growth():
    base = Fraction(3, 2)
    rows = []
    two_replica_opening = 1 - base ** -4
    for n in (2, 4, 6, 8):
        first = (1,) * (n // 2) + (-1,) * (n // 2)
        exponents = []
        for positive_positions in itertools.combinations(range(n), n // 2):
            positive_positions = set(positive_positions)
            second = tuple(1 if i in positive_positions else -1 for i in range(n))
            exponents.append(sum(first[i] * second[i] for i in range(n)))
        assert max(exponents) == n
        assert min(exponents) == -n
        opening = 1 - base ** (min(exponents) - max(exponents))
        assert opening == 1 - base ** (-2 * n)
        if n > 2:
            assert opening > two_replica_opening
        rows.append({
            "replicas": n,
            "distinct_second_site_permutations": len(exponents),
            "maximum_exponent": max(exponents),
            "minimum_exponent": min(exponents),
            "exact_opening_probability": rational(opening),
        })
    bad_probability = Fraction(1, 1000)
    four_replica_bad = 1 - (1 - bad_probability) ** 4
    assert four_replica_bad > 2 * bad_probability
    return {
        "exp_of_potential_bound": rational(base),
        "rows": rows,
        "four_replica_bad_union": rational(four_replica_bad),
        "two_replica_union_bound_not_valid_for_four": rational(2 * bad_probability),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", required=True, type=Path)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("cluster_cardinality_certificate.json"))
    parser.add_argument("--check", action="store_true",
                        help="Recompute and require exact agreement with the existing certificate.")
    args = parser.parse_args()
    sources = verify_sources(args.source_dir)
    cases = []
    supports = ((0, 1, 2), (1, 2, 3), (3, 4, 5), (0, 5),
                (1, 2, 3, 4), (1, 2, 3, 4))
    weights = (Fraction(1, 65536),) * len(supports)
    cases.append(verify_case(
        "overlap_cycle_parallel_labels", 6,
        tuple((i, (i + 1) % 6) for i in range(6)),
        supports, weights, independent_distribution(weights),
    ))
    supports = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 1, 2, 3, 4))
    weights = (Fraction(1, 2048),) * 5 + (Fraction(1, 65536),)
    cases.append(verify_case(
        "cycle_with_long_cover", 5,
        tuple((i, (i + 1) % 5) for i in range(5)),
        supports, weights, independent_distribution(weights),
    ))
    supports = ((0, 1), (0, 2), (0, 3), (0, 1, 2))
    weights = (Fraction(1, 256),) * 3 + (Fraction(1, 4096),)
    cases.append(verify_case(
        "star_with_overlapping_cover", 4, ((0, 1), (0, 2), (0, 3)),
        supports, weights, independent_distribution(weights),
    ))
    supports = ((0, 1, 2), (1, 2, 3), (0, 3), (0, 1), (0, 1))
    weights = (Fraction(1, 4096),) * 4 + (Fraction(1, 8192),)
    cases.append(verify_case(
        "dependent_bad_balls_independent_uniforms", 4,
        ((0, 1), (1, 2), (2, 3), (3, 0)), supports, weights,
        mutually_exclusive_bad_distribution(weights, 2),
    ))
    assert Fraction(1, 64) + 3 * Fraction(1, 16) == Fraction(13, 64)
    assert 8 * 1024 * 4 * 2048 == 2 ** 26
    certificate = {
        "status": "PASS",
        "claim": "Exact finite checks for a first-block connected-cover supplier; B08 remains open.",
        "source_ref": "dd8b8f0bfa02826bef7d94f874f9f5609e1be24b",
        "artifact_hashes": {
            filename: hashlib.sha256(Path(__file__).with_name(filename).read_bytes()).hexdigest()
            for filename in ("actual_cluster_cardinality.md", "verify_actual_cluster_cardinality.py")
        },
        "pinned_sources": sources,
        "arithmetic": "Python integers and fractions.Fraction; no floating-point decisions.",
        "parameter": "vartheta = 4 log(9/8), 4/9 <= vartheta <= 1/2",
        "cases": cases,
        "negative_controls": negative_controls(),
        "many_replica_opening_growth": verify_many_replica_growth(),
        "budget_sum": "13/64",
        "limit_coefficient_integer_factor": str(2 ** 26),
        "not_verified": [
            "Numerical evaluation of the full compact integral or its whitening constants.",
            "A cumulant identity from two-replica all-mark connectivity.",
            "Any later-block spectral gap or trajectory domain.",
            "A score increase or closure of B08.",
        ],
    }
    encoded = json.dumps(certificate, indent=2) + "\n"
    if args.check:
        assert args.output.read_text(encoding="utf-8") == encoded, "Certificate differs from exact recomputation."
    else:
        args.output.write_text(encoded, encoding="utf-8")
    totals = {
        key: sum(case[key] for case in cases)
        for key in ("joint_occurrence_checks", "witness_encoding_checks",
                    "pointwise_connection_checks", "connected_geometry_checks")
    }
    print(json.dumps({"status": "PASS", "mode": "check" if args.check else "write",
                      "cases": len(cases), **totals,
                      "certificate": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
