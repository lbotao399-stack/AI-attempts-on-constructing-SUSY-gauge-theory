"""Exact finite checks for the pinned bare collar locality consequence.

The imported integer fold is Guo's certified input, not a newly assumed
physical conditional measure. Every deciding operation here uses integers
or Fraction. See README.md for the analytic comparison and retained scope.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent


def ratio(value):
    return str(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    source = json.loads((HERE / "identity_fold_and_weights.json").read_text())
    assert source["source_commit"] == "b6da3a80ef3bb936fe933e0d1e50b116658e8965"
    assert source["source_npz_git_blob"] == "ede75016a600e5b6d40d3b74a3ce738e72592eb6"
    fold = source["fold"]
    scale = source["scale"]
    right = source["right_weights"]
    left = source["left_weights"]
    assert len(fold) == len(right) == len(left) == 81
    assert all(len(row) == 81 for row in fold)
    assert all(isinstance(a, int) and a >= 0 for row in fold for a in row)
    assert all(isinstance(w, int) and w > 0 for w in right + left)
    assert scale == 10**10

    # Reconstruct every side-nine site/collar residue and incidence.
    patch = set(product(range(9), repeat=4))
    collar = set()
    for site in patch:
        for axis in range(4):
            for step in (-1, 1):
                target = list(site)
                target[axis] += step
                target = tuple(target)
                if target not in patch:
                    collar.add(target)
    residue = lambda site: tuple(a % 3 for a in site)
    patch_counts = Counter(map(residue, patch))
    collar_counts = Counter(map(residue, collar))
    residues = list(product(range(3), repeat=4))
    incidence = [collar_counts[r] for r in residues]
    assert len(patch) == 6561 and len(collar) == 5832
    assert set(patch_counts.values()) == {81}
    assert incidence == [27 * sum(a != 1 for a in r) for r in residues]
    assert sorted({patch_counts[r] + collar_counts[r] for r in residues}) == [81, 108, 135, 162, 189]
    assert max(abs(x - y) for x in (3, 4, 5) for y in range(9)) == 5
    assert max(abs(x - y) for x in (3, 4, 5) for y in (-1, 9)) == 6

    # Guo's independently replayed exact input fold.
    max_column = max(sum(row[j] for row in fold) for j in range(81))
    max_row = max(map(sum, fold))
    assert Fraction(max_column, scale) == Fraction(189205297, 250000000)
    assert Fraction(max_row, scale) == Fraction(732992229, 625000000)
    assert Fraction(max_column * max_row, scale**2) == Fraction(138686012386637013, 156250000000000000)
    assert max_column * max_row < scale**2

    # Same exact scalar diagonal/gap and compact perturbation constants.
    D = Fraction(19577, 100000)
    K = Fraction(31, 100)
    C = Fraction(683, 100)
    eta_max = Fraction(12, 10**6)
    assert (C - 4 - 16 * eta_max)**2 > 8
    assert C - 4 - 16 * eta_max > 0
    # cos(pi/10)^2=(5+sqrt(5))/8; all quantities are positive.
    assert 8 * (1 - D / 4)**2 - 5 > 0
    assert (8 * (1 - D / 4)**2 - 5)**2 > 5
    radius = Fraction(952, 1000)
    assert radius > 1 - D / 4

    def return_probability(k):
        numerator = factorial(2 * k)
        count = sum(
            numerator // (factorial(a) * factorial(b) * factorial(c)
                          * factorial(k - a - b - c))**2
            for a in range(k + 1)
            for b in range(k - a + 1)
            for c in range(k - a - b + 1)
        )
        return Fraction(count, 8**(2 * k))

    diagonal_bound = (
        sum(return_probability(k) for k in range(17))
        + return_probability(16) * radius**2 / (1 - radius**2)
    ) / 4
    assert diagonal_bound < K

    delta = Fraction(2668113, 10**13)
    mu = Fraction(2, 10**9)
    assert 12 * delta <= eta_max
    increment = 8 * mu + (1 + mu)**8 - 1
    assert 0 < increment < D
    correction = K * C * (12 * delta) / D + 3 * K * (
        mu + (1 + mu) * increment / (D - increment)
    )
    right_ratios = [
        Fraction(sum(a * w for a, w in zip(row, right)), scale * right[i])
        + correction * incidence[i] * sum(right) / right[i]
        for i, row in enumerate(fold)
    ]
    weighted_incidence = sum(h * v for h, v in zip(incidence, left))
    left_ratios = [
        Fraction(sum(fold[i][j] * left[i] for i in range(81)), scale * left[j])
        + correction * weighted_incidence / left[j]
        for j in range(81)
    ]
    assert max(right_ratios) <= Fraction(9, 10)
    assert max(left_ratios) <= Fraction(9, 10)
    left_range = Fraction(max(left), min(left))
    assert left_range == Fraction(53151840787, 36195923237)
    assert left_range < Fraction(3, 2)

    # Full inherited two-variable coefficient norm, including baseline.
    inverse_block = K * (1 + 3 * increment / (D - increment))
    assert inverse_block < Fraction(1, 3)

    # Keep the full 6562-site residual footprint; no support is erased.
    q_distance = Fraction(9, 10) * Fraction(100, 99)**6
    q_paid = q_distance * Fraction(1000000, 1000000 - 6562)
    assert q_distance == Fraction(100000000000, 104608905489)
    assert q_paid == Fraction(50000000000000000, 51961230925590591)
    assert q_paid < Fraction(97, 100)
    assert Fraction(97, 100) - q_paid == Fraction(40239399782287327, 5196123092559059100)

    # Assembled inverse cost, residual-series cost, endpoint removal.
    patch_inverse_norm = Fraction(6561, 2) * Fraction(100, 99)**5 * Fraction(1000000, 1000000 - 6561)
    inverse_site = Fraction(3, 2) * patch_inverse_norm * Fraction(100, 3)
    assert patch_inverse_norm == Fraction(5000000000000000, 1439949099501)
    assert inverse_site == Fraction(250000000000000000, 1439949099501)
    assert inverse_site < 180000

    residual_hit = 189 * Fraction(97, 100) * Fraction(100, 3)**2
    inverse_hit = patch_inverse_norm * (81 * Fraction(100, 3) + residual_hit)
    assert residual_hit == 203700
    assert inverse_hit == Fraction(344000000000000000000, 479983033167)
    assert inverse_hit < 720000000
    assert inverse_hit > patch_inverse_norm * residual_hit

    result = {
        "status": "passed",
        "type": "exact finite arithmetic plus explicit analytic argument in README",
        "source_commit": source["source_commit"],
        "source_npz_git_blob": source["source_npz_git_blob"],
        "matrix_shape": [81, 81],
        "delta_cap": ratio(delta),
        "outer_two_mark_cap": ratio(mu),
        "right_ratio": ratio(max(right_ratios)),
        "left_ratio": ratio(max(left_ratios)),
        "both_ratio_upper_bound": "9/10",
        "left_weight_ratio": ratio(left_range),
        "patch_sites": len(patch),
        "residual_footprint_sites": len(patch) + 1,
        "collar_sites": len(collar),
        "patch_inverse_range": 5,
        "residual_range": 6,
        "root_patch_incidence_max": 189,
        "distance_weight_per_site": "100/99",
        "footprint_weight_per_site": "1000001/1000000",
        "paid_contraction_upper_bound": ratio(q_paid),
        "strict_relaxed_contraction": "97/100",
        "inverse_site_prefactor": ratio(inverse_site),
        "relaxed_inverse_site_prefactor": 180000,
        "normalized_residual_rooted_read_bound": ratio(residual_hit),
        "normalized_inverse_rooted_read_bound": ratio(inverse_hit),
        "excludes": [
            "actual conditional gauge measure admission",
            "original W5 complete activity norm",
            "new arbitrary gauge-mark or physical-source family",
            "generated next-scale operator or continuum construction",
            "milestone credit or formal proof-kernel verification",
        ],
    }
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
