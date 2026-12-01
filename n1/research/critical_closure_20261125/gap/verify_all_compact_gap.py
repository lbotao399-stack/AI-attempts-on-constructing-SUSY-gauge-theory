#!/usr/bin/env python3
"""Exact cell certificate for the unchanged Wilson--Majorana lifting operator.

Standard library only. This checks the finite 81-site rational identity.
The accompanying proof transfers it to all compact gauge fields and volumes.
"""

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path


def fraction_text(value):
    return str(value.numerator) + "/" + str(value.denominator)


def certificate():
    sites = list(itertools.product(range(3), repeat=4))
    index = {site: i for i, site in enumerate(sites)}

    # Reconstruct the actual increasing-coordinate root paths, rather than
    # presupposing the compressed tree recurrence used in the proof.
    edges = set()
    paths = []
    for site in sites:
        vertex = [0, 0, 0, 0]
        path = []
        for direction in range(4):
            for _ in range(site[direction]):
                left = index[tuple(vertex)]
                vertex[direction] += 1
                right = index[tuple(vertex)]
                edge = tuple(sorted((left, right)))
                edges.add(edge)
                path.append(edge)
        assert tuple(vertex) == site
        paths.append(path)
    assert len(sites) == 81 and len(edges) == 80
    assert max(map(len, paths)) == 8

    adjacency = [set() for _ in sites]
    for left, right in edges:
        adjacency[left].add(right)
        adjacency[right].add(left)
    parent = {}
    for i in range(1, 81):
        lower_neighbors = [v for v in adjacency[i] if v < i]
        assert len(lower_neighbors) == 1
        parent[i] = lower_neighbors[0]
        vertex = list(sites[i])
        direction = max(k for k in range(4) if vertex[k] != 0)
        vertex[direction] -= 1
        assert parent[i] == index[tuple(vertex)]

    # H = 108 (one half of the tree Laplacian - I/108).
    matrix = defaultdict(Fraction)
    for i, neighbors in enumerate(adjacency):
        matrix[i, i] = Fraction(54 * len(neighbors) - 1)
        for j in neighbors:
            matrix[i, j] = Fraction(-54)
    assert all(sum(matrix[i, j] for j in range(81)) == -1
               for i in range(81))
    pivots = {i: matrix[i, i] for i in range(81)}
    for i in range(80, 0, -1):
        assert pivots[i] != 0
        pivots[parent[i]] -= Fraction(2916) / pivots[i]
    assert pivots[0] != 0

    # Independently reconstruct the whole rational quadratic form from the
    # explicit completed squares. This checks every matrix entry, not just
    # a numerical eigenvalue or a determinant sign.
    reconstructed = defaultdict(Fraction)
    for i in range(1, 81):
        j = parent[i]
        reconstructed[i, i] += pivots[i]
        reconstructed[i, j] -= 54
        reconstructed[j, i] -= 54
        reconstructed[j, j] += Fraction(2916) / pivots[i]
    reconstructed[0, 0] += pivots[0]
    for i in range(81):
        for j in range(81):
            assert reconstructed[i, j] == matrix[i, j]
    inertia = Counter((value > 0) - (value < 0)
                      for value in pivots.values())
    assert inertia == {1: 80, -1: 1}

    # Verify the nine-entry compressed recurrence and the rational brackets
    # printed in the proof. All comparisons remain rational.
    compressed = {}
    brackets = {
        (3, 2): (5300, 5300), (3, 1): (5198, 5199),
        (2, 2): (5090, 5091), (2, 1): (4761, 4762),
        (1, 2): (4366, 4367), (1, 1): (3088, 3089),
        (0, 2): (323, 324), (0, 1): (-84318, -84317),
    }
    grouped = []
    for direction in range(3, -1, -1):
        for coordinate in (2, 1):
            degree = 4 - direction + (coordinate == 1)
            value = Fraction(54 * degree - 1)
            value -= sum((Fraction(2916) / compressed[k, 1]
                          for k in range(direction + 1, 4)), Fraction())
            if coordinate == 1:
                value -= Fraction(2916) / compressed[direction, 2]
            compressed[direction, coordinate] = value
            vertices = [i for i, site in enumerate(sites)
                        if any(site)
                        and max(k for k in range(4) if site[k]) == direction
                        and site[direction] == coordinate]
            assert len(vertices) == 3 ** direction
            assert all(pivots[i] == value for i in vertices)
            low, high = brackets[direction, coordinate]
            assert Fraction(low, 100) <= value <= Fraction(high, 100)
            grouped.append({
                "last_nonzero_direction": direction,
                "coordinate": coordinate,
                "multiplicity": len(vertices),
                "pivot": fraction_text(value),
                "bracket_numerators_over_100": [low, high],
            })
    root = Fraction(215) - sum(
        (Fraction(2916) / compressed[k, 1] for k in range(4)), Fraction())
    assert root == pivots[0]
    assert Fraction(669, 100) < root < Fraction(670, 100)

    # Exact scalar arithmetic in the uniform inverse and weighted locality
    # bounds. The exponential comparison is proved in the companion note.
    assert Fraction(1, 108) - Fraction(1, 216) == Fraction(1, 216)
    assert 32 * Fraction(1, 13824) == Fraction(1, 432)
    assert Fraction(1, 216) - Fraction(1, 432) == Fraction(1, 432)
    assert 8 * Fraction(1, 13824) <= Fraction(1, 2)

    return {
        "schema_version": 1,
        "task_issue": 69,
        "input_commit": "a573a6a4aab8412655530317e6e4fae2dac7e617",
        "route": "wilson_majorana",
        "arithmetic": "Python fractions.Fraction; no floating point",
        "sites": 81,
        "tree_edges": 80,
        "root_paths": 81,
        "maximum_path_length": 8,
        "matrix_identity_entries_checked": 6561,
        "scaled_shifted_tree_inertia": {"positive": 80, "negative": 1, "zero": 0},
        "constant_vector_eigenvalue_of_scaled_shifted_tree": -1,
        "compressed_pivots": grouped,
        "root_pivot": fraction_text(root),
        "root_bracket_numerators_over_100": [669, 670],
        "certified_lifted_cell_gap": "1/108",
        "uniform_signed_mass_interval": ["-1/216", "1/216"],
        "uniform_inverse_bound": 216,
        "weighted_inverse_bound": 432,
        "decay_exponent": "1/13824",
        "scope": "Exact finite cell certificate. Arbitrary gauge fields, all spin/color components, and volume uniformity follow from the written proof; no interacting critical-mass or all-depth theorem is certified.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = certificate()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    output = Path(__file__).with_name("all_compact_gap_certificate.json")
    if args.write:
        output.write_text(encoded, encoding="utf-8")
    else:
        assert output.read_text(encoding="utf-8") == encoded
    print("PASS: 81 root paths, 80 tree edges, 6561 exact matrix identities;")
    print("shifted tree inertia (80 positive, 1 negative, 0 zero); cell gap 1/108.")
    print("Certificate SHA-256:", hashlib.sha256(encoded.encode()).hexdigest())


if __name__ == "__main__":
    main()
