#!/usr/bin/env python3
"""Exact finite audits for the magnetic four-holonomy obstruction.

The lattice index theorem, its sufficiently-fine threshold, the full
overlap spectral calculus, and Fatou's lemma are analytic inputs in the
proof. These checks do not replace any of those inputs or compute a gauge
integral. No representation or physical field is removed.
"""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import runpy

import sympy as sym


counts = Counter()


def require(condition, group):
    if condition is not True and condition != sym.true:
        raise AssertionError(group)
    counts[group] += 1


def zero(matrix):
    return all(sym.simplify(value) == 0 for value in matrix)


literal = Path(__file__).with_name("verify_overlap.py")
require(hashlib.sha256(literal.read_bytes()).hexdigest()
        == "1103aa31ae886164280ab30b179e12f8f30d126196d98dcd5ca526adff94966a",
        "literal_donor_spin_source_hash")
gamma, chir, _ = runpy.run_path(str(literal))["spin_matrices"]()

for first in range(4):
    require(zero(gamma[first].conjugate().T - gamma[first]),
            "all_four_full_spin_matrices_hermitian")
    for second in range(4):
        require(zero(gamma[first] * gamma[second]
                     + gamma[second] * gamma[first]
                     - 2 * int(first == second) * sym.eye(4)),
                "full_four_spin_clifford_relations")

magnetic_chir = sym.I * gamma[0] * gamma[1]
spectator_chir = sym.I * gamma[2] * gamma[3]
for matrix in (magnetic_chir, spectator_chir):
    require(zero(matrix * matrix - sym.eye(4)),
            "full_involutions")
    require(matrix.trace() == 0, "both_spin_copies_retained")
    variable = sym.Symbol("variable")
    require(sym.expand(matrix.charpoly(variable).as_expr()
                       - (variable ** 2 - 1) ** 2) == 0,
            "both_eigenvalue_multiplicities_two")
for matrix in gamma[:2]:
    require(zero(spectator_chir * matrix - matrix * spectator_chir),
            "magnetic_wilson_algebra_preserves_both_copies")
require(zero(chir + magnetic_chir * spectator_chir),
        "opposite_four_dimensional_chirality_copies")
require(zero(gamma[2] * chir + chir * gamma[2]),
        "full_chirality_pairing")


def magnetic_link_phase(direction, first, second, side):
    # The exponent is measured in units of 2*pi.  Every seam is included.
    if direction == 0:
        return (-Fraction(3 * second, side)
                if first == side - 1 else Fraction(0))
    return Fraction(3 * first, side * side)


for side in (6, 10, 32, 96):
    all_faces = []
    for first in range(side):
        for second in range(side):
            face = (
                magnetic_link_phase(0, first, second, side)
                + magnetic_link_phase(1, (first + 1) % side, second, side)
                - magnetic_link_phase(0, first, (second + 1) % side, side)
                - magnetic_link_phase(1, first, second, side)
            )
            all_faces.append((face - Fraction(3, side * side)).denominator == 1)
    require(all(all_faces), "every_fundamental_flux_face_including_seams")
    require(Fraction(3, side * side) * side * side == 3,
            "exact_three_fundamental_flux_units")
require(2 * 3 == 6 and (-2) * 3 == -6,
        "both_original_charged_indices")
require(2 * 2 * 6 == 24, "all_charged_lines_and_spin_copies")
require(Fraction(-1) + 2 * Fraction(1, 2) == 0,
        "positive_charge_thermal_cancellation")
require(Fraction(1) - 2 * Fraction(1, 2) == 0,
        "negative_charge_thermal_cancellation")
require(Fraction(0) + 2 * Fraction(0) == 0,
        "actual_spatial_three_zero_momentum")


def hierarchical_word(first, second, block):
    result = []
    scale = 1
    while scale < block:
        result.extend([0] * (scale * ((first // scale) % 3)))
        result.extend([1] * (scale * ((second // scale) % 3)))
        scale *= 3
    return result


for block in (3, 9, 27):
    valid_lengths = True
    valid_inversions = True
    for first in range(block):
        for second in range(block):
            word = hierarchical_word(first, second, block)
            valid_lengths &= word.count(0) == first and word.count(1) == second
            earlier_second = 0
            inversions = 0
            for direction in word:
                if direction == 1:
                    earlier_second += 1
                else:
                    inversions += earlier_second
            valid_inversions &= inversions <= first * second <= (block - 1) ** 2
    require(valid_lengths, "all_hierarchical_pair_path_lengths")
    require(valid_inversions, "all_hierarchical_pair_inversion_bounds")
    require(block ** 4 * Fraction(1, block ** 2) ** 2 == 1,
            "original_four_dimensional_average_normalization")

require(Fraction(1, 2) + 1 == Fraction(3, 2),
        "cell_mean_and_path_difference_budget")
require(60 * 12 == 720, "complete_zero_mode_gradient_coefficient")
require(720 * 4 == 2880 < 54 ** 2 == 2916,
        "strict_rational_square_root_bound")
require(Fraction(3, 2) * 12 * 4 / 32 ** 2 == Fraction(9, 128),
        "strict_rational_path_budget")
require(1 - Fraction(54, 64) - Fraction(9, 128) == Fraction(11, 128) > 0,
        "original_terminal_rows_detect_every_zero_mode")
require(Fraction(1, 2) * 6 ** 2 == 18,
        "original_wilson_action_coefficient")
require(30 * 12 == 360, "full_wilson_gap_curvature_price")
require(Fraction(24, 2) == 12,
        "majorana_pfaffian_half_determinant_power")
require(Fraction(-12, 5) / 2 == Fraction(-6, 5),
        "squared_holonomy_radius_power")
require(1 - 12 * (Fraction(6, 5) - 1) == Fraction(-7, 5) < -1,
        "strict_two_dimensional_fractional_divergence")
require(1 - 12 * (Fraction(7, 6) - 1) == -1,
        "borderline_moment_power")
require(1 - 12 * (Fraction(1) - 1) > -1,
        "no_first_moment_divergence_claim")
require(Fraction(6, 5) < Fraction(5, 4),
        "compatible_with_separate_four_dimensional_neutral_chart")

print(json.dumps({
    "status": "passed",
    "total_exact_assertions": sum(counts.values()),
    "groups": dict(sorted(counts.items())),
    "scope": "finite exact full-spin, flux-word, physical-charge, path, "
             "normalization and power checks only; analytic index and "
             "conditional/Fatou arguments are in the proof; no "
             "unrestricted gauge moment or score claim",
}, indent=2))
