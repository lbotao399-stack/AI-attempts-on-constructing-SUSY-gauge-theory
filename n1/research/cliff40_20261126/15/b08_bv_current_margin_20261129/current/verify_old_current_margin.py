#!/usr/bin/env python3
"""Exact finite checks for the full-current scalar-budget obstruction.

The analytic all-period results are in old_current_margin_obstruction.md.
This verifier evaluates no physical lattice center or determinant.
Default operation is read-only. Authoring: --write-certificate.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parent
INPUT_COMMIT = "de25a119e610177b1b97456b57e6f7380c62cc61"
INPUT_TREE = "0b7e26b1116fe77b3e873a3eb6a04b51b18c46ef"
SOURCE_PINS = {
    "inputs/structured_character_tail.md": (
        "ba54a0a49b0010a291bbb33ec7a01e753ad82a30",
        "702a13de560eceaa21e0c7129f547d045eae36c9a024fec80e6e44c1ae2f70ec",
    ),
    "inputs/exact_independent_link_integration.md": (
        "14c58b9a8c7c76cd9b2d757a53e9be898a26e34f",
        "b1405995dcad5cfcc1c10ad1433c19d6a9883dfb5c8b346ed57126727ca2aaa6",
    ),
    "inputs/complete_current_absolute_normalization.md": (
        "ee87acb2932d1e72a5e80942dcbd982323f8d115",
        "8c4fefa999d9fb278b36db74696a27d2d540670129da7ce58627e81e7436bf10",
    ),
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_sources() -> dict:
    manifest = json.loads((ROOT / "source_provenance.json").read_text())
    assert manifest["input_commit"] == INPUT_COMMIT
    assert manifest["input_tree"] == INPUT_TREE
    assert manifest["input_pull_request"] == 229
    assert set(SOURCE_PINS) == {entry["local_path"] for entry in manifest["sources"]}
    for entry in manifest["sources"]:
        data = (ROOT / entry["local_path"]).read_bytes()
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        expected_blob, expected_sha256 = SOURCE_PINS[entry["local_path"]]
        assert git_blob == expected_blob == entry["git_blob"]
        assert hashlib.sha256(data).hexdigest() == expected_sha256 == entry["sha256"]
        assert len(data) == entry["bytes"]
    return {"source_files": 3, "all_exact_source_hashes_match": True}


def selected_temporal_link(site: tuple[int, ...], direction: int) -> bool:
    return direction == 0 and sum(site[1:]) % 3 == 0


def shift(site: tuple[int, ...], direction: int, period: int) -> tuple[int, ...]:
    return tuple((x + int(i == direction)) % period for i, x in enumerate(site))


def verify_batch() -> dict:
    cases = []
    for period in (3, 6, 9):
        incidence = {
            site: 0
            for site in itertools.product(range(period), repeat=4)
            if selected_temporal_link(site, 0)
        }
        plaquette_counts = {0: 0, 1: 0}
        for site in itertools.product(range(period), repeat=4):
            for first, second in itertools.combinations(range(4), 2):
                edges = (
                    (site, first),
                    (shift(site, first, period), second),
                    (shift(site, second, period), first),
                    (site, second),
                )
                selected = [location for location, direction in edges if selected_temporal_link(location, direction)]
                assert len(selected) <= 1
                plaquette_counts[len(selected)] += 1
                for location in selected:
                    incidence[location] += 1
        assert len(incidence) == period**4 // 3
        assert set(incidence.values()) == {6}
        assert plaquette_counts == {0: 4 * period**4, 1: 2 * period**4}
        cases.append({
            "period": period,
            "selected_links": len(incidence),
            "plaquettes_touching_selected_batch": plaquette_counts[1],
            "remaining_plaquettes": plaquette_counts[0],
            "each_selected_link_has_six_incident_plaquettes": True,
        })
    return {
        "group": "exact_periodic_disjoint_batch",
        "cases": cases,
        "scope": "Incidence fixtures only; periods below 36 are not physical endpoint evidence. The all-period argument is geometric and is stated in the proof.",
    }


def log_bounds(argument: Fraction, terms: int = 32) -> tuple[Fraction, Fraction]:
    assert argument > 1
    ratio = (argument - 1) / (argument + 1)
    lower = 2 * sum((ratio ** (2 * k + 1) / (2 * k + 1) for k in range(terms)), Fraction())
    tail = 2 * ratio ** (2 * terms + 1) / ((2 * terms + 1) * (1 - ratio**2))
    return lower, lower + tail


def scaled_interval(lower: Fraction, upper: Fraction, scale: int = 10**18) -> dict:
    lower_numerator = (lower * scale).numerator // (lower * scale).denominator
    upper_numerator = -((-upper * scale).numerator // (-upper * scale).denominator)
    return {"lower_numerator": lower_numerator, "upper_numerator": upper_numerator, "common_denominator": scale}


def verify_original_tail_and_margin() -> dict:
    log2_lower, log2_upper = log_bounds(Fraction(2))
    log_three_halves_lower, log_three_halves_upper = log_bounds(Fraction(3, 2))
    beta_lower = 16 * log2_lower + 8 * log_three_halves_lower
    beta_upper = 16 * log2_upper + 8 * log_three_halves_upper
    assert Fraction(14) < beta_lower < beta_upper < 15
    assert 229 < 16 * beta_lower < 16 * beta_upper < 230
    assert beta_upper < 36
    assert log2_lower > Fraction(1, 2)
    assert 4 * log2_lower > 1
    assert beta_lower / 4 > 3

    # First omitted Bessel coefficient, using beta in (14,15).
    first_omitted_lower = Fraction(2 * 230**2 * 7**230, 15 * 36**4 * math.factorial(230))
    assert first_omitted_lower > Fraction(1, 36**276)
    assert Fraction(1, 36**128) < Fraction(1, 192)

    # Exact constants used to extend the proof to every original period.
    exponential_four_partial = sum((Fraction(4**k, math.factorial(k)) for k in range(5)), Fraction())
    assert exponential_four_partial == Fraction(103, 3) > 34
    exponential_one_upper = sum((Fraction(1, math.factorial(k)) for k in range(9)), Fraction())
    exponential_one_upper += Fraction(1, math.factorial(9)) / (1 - Fraction(1, 10))
    assert exponential_one_upper < 3
    assert 144**3 == 1728**2
    assert Fraction(1, 1728) < Fraction(1, 1024)
    assert Fraction(6, 36**2) == Fraction(1, 216) < Fraction(1, 32)
    assert Fraction(1, 32) + Fraction(1, 32) == Fraction(1, 16)
    assert 36**3 // 3 == 15552 > 276
    assert 36**4 // 3 == 559872
    assert 4 + 17 * 4 * 4 == 276
    assert Fraction(6, 192) == Fraction(1, 32)
    assert 16 <= 17 and 2 * 17 == 34
    return {
        "group": "actual_cutoff_tail_and_margin",
        "period": 36,
        "beta_interval": scaled_interval(beta_lower, beta_upper),
        "first_omitted_bessel_index": 230,
        "character_cutoff": 228,
        "first_positive_omitted_series_term_exceeds_36_power_minus_276": True,
        "all_period_constants_checked_exactly": True,
        "selected_link_count_at_36": 559872,
        "necessary_cutoff_condition": "beta_N + (J+2) log(2(J+2)/beta_N) > (N^4/3) log 16, when J+2 >= beta_N and q <= 1/192",
        "physical_current_or_second_moment_evaluated": False,
    }


def add(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    result = [0] * max(len(left), len(right))
    for index, value in enumerate(left):
        result[index] += value
    for index, value in enumerate(right):
        result[index] += value
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return tuple(result)


def multiply(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    result = [0] * (len(left) + len(right) - 1)
    for i, value_i in enumerate(left):
        for j, value_j in enumerate(right):
            result[i + j] += value_i * value_j
    return tuple(result)


def haar_class_integral(polynomial: tuple[int, ...]) -> Fraction:
    total = Fraction()
    for degree, coefficient in enumerate(polynomial):
        if degree % 2 == 0:
            half_degree = degree // 2
            total += coefficient * Fraction(math.factorial(degree), 4**half_degree * math.factorial(half_degree) * math.factorial(half_degree + 1))
    return total


def verify_complete_degree_constant() -> dict:
    # These are full character polynomials; no source component is selected.
    characters = [(1,), (0, 2)]
    for label in range(1, 13):
        next_character = add(multiply((0, 2), characters[-1]), tuple(-v for v in characters[-2]))
        characters.append(next_character)
    assert len(characters) == 14
    pair_count = 0
    for first, second in itertools.product(range(14), repeat=2):
        assert haar_class_integral(multiply(characters[first], characters[second])) == int(first == second)
        pair_count += 1
    for label, character in enumerate(characters):
        assert sum(character) == label + 1
    exact_evaluation_polynomial = (0,)
    for label, character in enumerate(characters):
        exact_evaluation_polynomial = add(exact_evaluation_polynomial, tuple((label + 1) * value for value in character))
    full_dimension = sum(dimension**2 for dimension in range(1, 15))
    assert full_dimension == 14 * 15 * 29 // 6 == 1015
    assert sum(exact_evaluation_polynomial) == 1015
    assert haar_class_integral(multiply(exact_evaluation_polynomial, exact_evaluation_polynomial)) == 1015
    return {
        "group": "complete_degree_thirteen_evaluation_constant",
        "degree_cap": 13,
        "full_matrix_coefficient_dimension": full_dimension,
        "character_orthogonality_pairs_checked": pair_count,
        "exact_evaluation_polynomial_value_at_identity": 1015,
        "exact_evaluation_polynomial_haar_square_norm": 1015,
        "source_or_spinor_polynomial_replaced": False,
        "scope": "Tests the exact Haar constant used in the inequality for the original complete polynomial. It evaluates no physical source center.",
    }


def verify_grouped_budget_obstruction() -> dict:
    assert (3 * 1024)**3 == 28991029248
    assert 12**4 * 1015**2 == 21362745600
    assert (3 * 1024)**3 > 12**4 * 1015**2
    assert 864 < 36**2 < 36**127
    assert Fraction(216, 36**127) < Fraction(1, 4)
    assert 36**3 // 6 == 7776 > 276
    assert Fraction(1, 4) + Fraction(1, 4) == Fraction(1, 2)
    assert 4 * 36**4 >= 1
    # Exact algebraic first-term lower relation: 1-s^M >= 1-s=q,
    # for 0<=s<=1 and every positive integer M. Factorization verifies
    # it without exponentiating a full physical-volume rational.
    factorization_cases = 0
    for retained_mass in (Fraction(1, 7), Fraction(1, 2), Fraction(6, 7)):
        for exponent in (1, 2, 7, 36):
            assert 1 - retained_mass**exponent == (1 - retained_mass) * sum((retained_mass**k for k in range(exponent)), Fraction())
            assert 1 - retained_mass**exponent >= 1 - retained_mass
            factorization_cases += 1
    return {
        "group": "source_degree_obstruction_to_grouped_budget",
        "minimum_beta_for_claim": 1024,
        "exact_fourth_power_comparison": [28991029248, 21362745600],
        "geometric_first_term_factorization_cases": factorization_cases,
        "center_upper_scale": "2^(-N^4/3) [exp(-12 beta_N) 2 I_1(12 beta_N)/(12 beta_N)]^(N^4/6)",
        "grouped_budget_lower_scale": "q_NJ [exp(-12 beta_N) 2 I_1(12 beta_N)/(12 beta_N)]^(N^4/6)",
        "strict_comparison": "2^(-N^4/3) < N^(-276) < q_NJ",
        "lower_bound_on_actual_signed_error_claimed": False,
        "positive_source_contracted_margin_claimed": False,
    }


def certificate() -> dict:
    sources = verify_sources()
    groups = [verify_batch(), verify_original_tail_and_margin(), verify_complete_degree_constant(), verify_grouped_budget_obstruction()]
    return {
        "author": "ChatGPT, GPT-6 Astra Pro, /root/current_margin_40",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "source_verification": sources,
        "exact_scientific_groups_passed": len(groups),
        "groups": groups,
        "analytic_claim_scope": {
            "old_scalar_budget": "Strictly negative current lower margin for every 3|N, N>=36, |m|<=1/2592 at beta_N=4 log N and J=ceil(64 log N)-2.",
            "grouped_scalar_budget": "Strictly negative current lower margin for every same original mass and period with beta_N>=1024 at the inherited cutoff.",
            "finite_checks_are_not_all_period_machine_proof": True,
        },
        "physical_center_evaluated": False,
        "physical_haar_second_moment_evaluated": False,
        "physical_endpoint_or_determinant_margin_obtained": False,
        "admissible_tuned_mass_sequence_obtained": False,
        "completion_increment": "0.00",
        "reviewed_score_unchanged": "40.44",
        "proof_sha256": sha256(ROOT / "old_current_margin_obstruction.md"),
        "verifier_sha256": sha256(Path(__file__)),
        "source_provenance_sha256": sha256(ROOT / "source_provenance.json"),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true", help="Write the deterministic author certificate instead of checking it read-only.")
    args = parser.parse_args()
    result = certificate()
    path = ROOT / "old_current_margin_certificate.json"
    if args.write_certificate:
        path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(path.read_text()) == result, "Certificate differs from exact replay; rerun author mode only after independent review of intended changes."
    print("PASS: 4 exact mathematical groups; 3 pinned source files; no physical center or tuning claim; completion increment 0.00.")


if __name__ == "__main__":
    main()
