"""Exact finite group counts and separate real gauge probes for the first native block."""
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import argparse
import json

AXES = tuple(range(4))
PLANES = tuple(combinations(AXES, 2))


def wedge_trace(permutation, signs, k):
    result = 0
    for sector in combinations(AXES, k):
        image = [permutation[i] for i in sector]
        if sorted(image) != list(sector):
            continue
        inversions = sum(image[i] > image[j] for i in range(k) for j in range(i + 1, k))
        result += (-1) ** inversions * prod(signs[i] for i in sector)
    return result


def count_channels(signed):
    totals = [0, 0, 0, 0]
    order = 0
    for permutation in permutations(AXES):
        for signs in product((1, -1), repeat=4) if signed else [(1, 1, 1, 1)]:
            squared_perm = [permutation[permutation[i]] for i in AXES]
            squared_signs = [signs[i] * signs[permutation[i]] for i in AXES]
            exterior = [wedge_trace(permutation, signs, k) for k in range(5)]
            totals[0] += exterior[0] + exterior[3] + exterior[4]
            totals[1] += exterior[1] * (exterior[1] + exterior[2])
            totals[2] += (exterior[2] ** 2 + wedge_trace(squared_perm, squared_signs, 2)) // 2
            totals[3] += exterior[3]
            order += 1
    assert all(total % order == 0 for total in totals)
    return [total // order for total in totals]


def invariant_columns(channels):
    scalar = []
    longitudinal = []
    for p, q in channels:
        scalar.append(int(p == q))
        left = [int(i == p[1]) - int(i == p[0]) for i in AXES]
        right = [int(i == q[1]) - int(i == q[0]) for i in AXES]
        longitudinal.append((1 if p == q else 2) * sum(x*y for x, y in zip(left, right)))
    return scalar, longitudinal


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate", nargs="?", type=Path,
        default=Path(__file__).resolve().parents[3] / "stage40_connected_20261124"
                / "extraction" / "finite_cutoff_gauge_probes_certificate.json",
    )
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    originals, corners = count_channels(False), count_channels(True)
    assert originals == [1, 3, 2, 0] and corners == [1, 1, 1, 0]
    columns = invariant_columns(data["channels"])
    rows = [[sum(x*y for x, y in zip(row, column)) for column in columns]
            for row in data["integer_response_matrix"][:2]]
    determinant = rows[0][0] * rows[1][1] - rows[1][0] * rows[0][1]
    assert determinant != 0
    print(f"mass, kinetic, curvature-pair, Chern-Simons: original {originals}, corners {corners}")
    print(f"two integer quadratic response rows: {rows}; determinant {determinant}")


if __name__ == "__main__":
    main()
