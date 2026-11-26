"""Exact finite checks for the full 21-channel compact completion.

Human operator: Li Botao.
AI author: ChatGPT GPT-6 Astra Pro, background-locality agent.
Task: stage45-complete-interface-20261124, Issue 74, parent Issue 72.
Input: a573a6a4aab8412655530317e6e4fae2dac7e617.

This checks full noncommuting SU(2) loop identities on three periodic
four-dimensional lattices. It is not a test of an RG coefficient estimate,
a source theorem, or cutoff-uniform physical next-input membership.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import hashlib
import json


BASE = Path(__file__).resolve().parent
PLANES = list(combinations(range(4), 2))
CHANNELS = list(combinations_with_replacement(range(6), 2))
IDENTITY = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))


def multiply(left, right):
    """Quaternion product, representing U=w I-i(a.sigma), without floats."""
    w, x, y, z = left
    v, a, b, c = right
    return (
        w * v - x * a - y * b - z * c,
        w * a + x * v + y * c - z * b,
        w * b - x * c + y * v + z * a,
        w * c + x * b - y * a + z * v,
    )


def inverse(value):
    return (value[0], -value[1], -value[2], -value[3])


def trace_product(left, right):
    """Tr(A B) for the Hermitian matrices from two quaternion vectors."""
    return 2 * sum(x * y for x, y in zip(left, right))


def add_vectors(left, right, sign=1):
    return tuple(x + sign * y for x, y in zip(left, right))


def leaves(mu, nu):
    return (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )


def loop_geometry(root, steps, period=None):
    position = list(root)
    vertices = {tuple(position)}
    edges = set()
    for direction, sign in steps:
        if sign < 0:
            position[direction] -= 1
        edge_position = tuple(position)
        if period is not None:
            edge_position = tuple(x % period for x in edge_position)
        edges.add((edge_position, direction))
        if sign > 0:
            position[direction] += 1
        vertex = tuple(position)
        if period is not None:
            vertex = tuple(x % period for x in vertex)
        vertices.add(vertex)
    assert tuple(position) == root
    return vertices, edges


def oriented_loop(root, steps, links, period):
    position = list(root)
    result = IDENTITY
    for direction, sign in steps:
        if sign < 0:
            position[direction] -= 1
        key = (tuple(x % period for x in position), direction)
        link = links[key]
        result = multiply(result, link if sign > 0 else inverse(link))
        if sign > 0:
            position[direction] += 1
    assert tuple(position) == root
    assert sum(x * x for x in result) == 1
    return result


def coupling_patterns():
    patterns = []
    for serial, (first, second) in enumerate(CHANNELS):
        for sign in (-1, 1):
            values = [Fraction(0)] * 21
            values[serial] = sign * Fraction(1, 4 if first == second else 2)
            patterns.append((f"single_{first}_{second}_{sign}", values))
    for seed in range(6):
        values = [
            Fraction((-1) ** (serial + seed + serial // 4)
                     * (1 + (7 * seed + 11 * serial) % 5), 4096)
            for serial in range(21)
        ]
        assert all(values)
        patterns.append((f"dense_{seed}", values))
    return patterns


def completion_parameters(values):
    coefficients = dict(zip(CHANNELS, values))
    row_half_sums = [
        sum(abs(coefficients[tuple(sorted((first, second)))])
            for second in range(6) if second != first) / 2
        for first in range(6)
    ]
    reserve_cost = max(
        [Fraction(0)] + [row_half_sums[first] - coefficients[(first, first)]
                         for first in range(6)]
    )
    diagonal = [
        reserve_cost + coefficients[(first, first)] - row_half_sums[first]
        for first in range(6)
    ]
    assert reserve_cost <= Fraction(1, 4)
    assert all(value >= 0 for value in diagonal)
    return coefficients, reserve_cost, diagonal


def check_geometry():
    root = (0, 0, 0, 0)
    per_plane = []
    leaf_vertex_max = leaf_edge_max = pair_vertex_max = pair_edge_max = 0
    for mu, nu in PLANES:
        geometries = [loop_geometry(root, leaf) for leaf in leaves(mu, nu)]
        for vertices, edges in geometries:
            leaf_vertex_max = max(leaf_vertex_max, len(vertices))
            leaf_edge_max = max(leaf_edge_max, len(edges))
        for first, second in combinations(geometries, 2):
            pair_vertex_max = max(pair_vertex_max, len(first[0] | second[0]))
            pair_edge_max = max(pair_edge_max, len(first[1] | second[1]))
        per_plane.append((set.union(*(entry[0] for entry in geometries)),
                          set.union(*(entry[1] for entry in geometries))))
    geometry = {
        "leaf_sites": leaf_vertex_max,
        "leaf_links": leaf_edge_max,
        "two_leaves_sites": pair_vertex_max,
        "two_leaves_links": pair_edge_max,
        "clover_sites": max(len(entry[0]) for entry in per_plane),
        "clover_links": max(len(entry[1]) for entry in per_plane),
        "two_clovers_sites": max(len(a[0] | b[0])
                                 for a, b in combinations(per_plane, 2)),
        "two_clovers_links": max(len(a[1] | b[1])
                                 for a, b in combinations(per_plane, 2)),
    }
    assert geometry == {
        "leaf_sites": 4, "leaf_links": 4,
        "two_leaves_sites": 7, "two_leaves_links": 8,
        "clover_sites": 9, "clover_links": 12,
        "two_clovers_sites": 17, "two_clovers_links": 24,
    }
    return geometry


def check_period(period, patterns):
    palette = [
        IDENTITY, (-Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0)),
        (Fraction(3, 5), Fraction(0), Fraction(4, 5), Fraction(0)),
        (Fraction(3, 5), Fraction(0), Fraction(0), Fraction(4, 5)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(2, 3), Fraction(1, 3), Fraction(2, 3), Fraction(0)),
    ]
    assert all(sum(x * x for x in value) == 1 for value in palette)
    sites = list(product(range(period), repeat=4))
    links = {
        (site, direction): palette[
            (sum((index + 2) * value + (index + 1) * value * value
                 for index, value in enumerate(site))
             + 2 * direction + direction * sum(site) + period) % len(palette)
        ]
        for site in sites for direction in range(4)
    }
    assert len(links) == 4 * period ** 4
    assert any(multiply(a, b) != multiply(b, a)
               for a, b in combinations(set(links.values()), 2))
    action = Fraction(0)
    quartic = Fraction(0)
    variance = Fraction(0)
    clovers = {}
    positive_scalars = []
    leaf_scalars = []
    for site in sites:
        clovers[site] = []
        for mu, nu in PLANES:
            loops = [oriented_loop(site, steps, links, period)
                     for steps in leaves(mu, nu)]
            positive_scalars.append(loops[0][0])
            leaf_scalars.extend(value[0] for value in loops)
            action += 4 * (1 - loops[0][0])
            quartic += 2 * (1 - loops[0][0]) ** 2
            vectors = [value[1:] for value in loops]
            mean = tuple(sum(value[index] for value in vectors) / 4
                         for index in range(3))
            clovers[site].append(mean)
            local_variance = sum(
                trace_product(add_vectors(left, right, -1),
                              add_vectors(left, right, -1)) / 16
                for left, right in combinations(vectors, 2)
            )
            assert (sum(trace_product(value, value) for value in vectors) / 4
                    - trace_product(mean, mean)) == local_variance
            variance += local_variance
    assert Counter(leaf_scalars) == Counter({key: 4 * count
                                           for key, count in Counter(positive_scalars).items()})
    channel_values = [
        sum(trace_product(clovers[site][first], clovers[site][second])
            for site in sites)
        for first, second in CHANNELS
    ]
    diagonal_sum = sum(channel_values[CHANNELS.index((first, first))]
                       for first in range(6))
    assert action - diagonal_sum == quartic + variance
    assert quartic >= 0 and variance >= 0
    positive_pair_values = {
        (first, second, sign): sum(
            trace_product(add_vectors(clovers[site][first], clovers[site][second], sign),
                          add_vectors(clovers[site][first], clovers[site][second], sign))
            for site in sites
        )
        for first, second in combinations(range(6), 2) for sign in (-1, 1)
    }
    for _, values in patterns:
        coefficients, reserve_cost, diagonal = completion_parameters(values)
        original = action / 2 + sum(a * b for a, b in zip(values, channel_values))
        completed = (Fraction(1, 2) - reserve_cost) * action
        completed += reserve_cost * (quartic + variance)
        completed += sum(diagonal[first] * channel_values[CHANNELS.index((first, first))]
                         for first in range(6))
        for first, second in combinations(range(6), 2):
            coefficient = coefficients[(first, second)]
            if coefficient:
                completed += (abs(coefficient) / 2
                              * positive_pair_values[(first, second, 1 if coefficient > 0 else -1)])
        assert original == completed
        assert completed >= action / 4
    return {
        "period": period,
        "sites": len(sites),
        "positive_links": len(links),
        "positive_plaquettes": 6 * len(sites),
        "clover_leaves": 24 * len(sites),
        "noncommuting_links_present": any(
            multiply(a, b) != multiply(b, a) for a, b in combinations(set(links.values()), 2)
        ),
        "plaquette_leaf_trace_multiplicity_four": True,
        "all_clover_variance_residuals_zero": True,
        "full_wilson_clover_gap_residual_zero": True,
        "signed_coupling_patterns_checked": len(patterns),
        "all_21_channels_retained": True,
        "all_completion_residuals_zero": True,
        "retained_quarter_wilson_reserve": True,
        "action": str(action),
        "quartic_gap": str(quartic),
        "variance_gap": str(variance),
    }


def main():
    patterns = coupling_patterns()
    for _, values in patterns:
        completion_parameters(values)
    result = {
        "task_id": "stage45-complete-interface-20261124",
        "issue": 74,
        "parent_issue": 72,
        "input_commit": "a573a6a4aab8412655530317e6e4fae2dac7e617",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT GPT-6 Astra Pro, background-locality agent",
        "arithmetic": "Python integers and fractions.Fraction; no floating point",
        "geometry": check_geometry(),
        "real_coordinate_bounds": [12, 24, 36, 72],
        "root_placement_bounds": [24, 252, 9, 17],
        "word_budget_multipliers": ["8*rho", "rho/2", "2*t_p", "4*abs(lambda_pq)"],
        "moment_multipliers": [312, 6300, 333, 2482],
        "patterns": [{"name": name, "lambda_over_c": list(map(str, values))}
                     for name, values in patterns],
        "periodic_checks": [check_period(period, patterns) for period in (1, 2, 3)],
        "total_coupling_identity_checks": 3 * len(patterns),
        "all_residuals_exactly_zero": True,
        "scope": (
            "Finite noncommuting compact algebra and support geometry only. "
            "No generated-coupling estimate, stationary composition theorem, "
            "physical source bound, C15 closure, or scientific points."
        ),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    destination = BASE / "positive_clover_completion_certificate.json"
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "all_residuals_exactly_zero": result["all_residuals_exactly_zero"],
        "periods": [entry["period"] for entry in result["periodic_checks"]],
        "coupling_identity_checks": result["total_coupling_identity_checks"],
        "geometry": result["geometry"],
        "certificate": destination.name,
    }, indent=2))


if __name__ == "__main__":
    main()
