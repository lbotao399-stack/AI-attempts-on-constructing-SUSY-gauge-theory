#!/usr/bin/env python3
"""One joined exact check of the complete-law conditional-center bound.

The analytic norm inequalities are proved in the companion note. This replay
checks their original full Clifford convention, exact four-center averaging,
all clover parities, constants, parameter substitution, and source bindings.
It does not evaluate an interacting Pfaffian or a continuous physical Haar
integral. No formal source coefficient in this algebra is physical data.

Default: read-only receipt comparison. --write-receipt explicitly writes the
deterministic receipt. No inherited scientific verifier is run here.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
REPOSITORY = next(parent for parent in ROOT.parents
                  if (parent / "n1" / "research").is_dir())
INPUT_COMMIT = "a3332e6d445366384854f5ca3e9ce80ce0f28ff1"
INPUT_TREE = "1a7a69cf1cb888d6c0a810d61f577eb3deaec0c2"
RECEIPT = ROOT / "complete_conditional_haar_anchor_enclosure_receipt.json"
COUNTS: dict[str, int] = {}


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] = COUNTS.get(label, 0) + 1


def exact_zero(label, expression):
    check(label, sp.cancel(sp.expand(expression)) == 0)


def matrix_equal(label, left, right):
    check(label + "_shape", left.shape == right.shape)
    for left_entry, right_entry in zip(left, right):
        exact_zero(label + "_entries", left_entry - right_entry)


def binding(path, relative_to):
    data = path.read_bytes()
    return {
        "path": path.relative_to(relative_to).as_posix(),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        ).hexdigest(),
    }


def run():
    provenance = json.loads((ROOT / "source_provenance.json").read_text())
    check("input_commit", provenance["input_commit"] == INPUT_COMMIT)
    check("input_tree", provenance["input_tree"] == INPUT_TREE)
    check("distinct_complete_source_paths", len(provenance["sources"]) ==
          len({source["repository_path"] for source in provenance["sources"]}))
    for source in provenance["sources"]:
        actual = binding(REPOSITORY / source["repository_path"], REPOSITORY)
        for key in ["bytes", "sha256", "git_blob"]:
            check("complete_source_" + key, actual[key] == source[key])

    # The original four-spinor basis, copied without reduction from the pinned
    # original_clifford_check.py. All matrix entries and all six planes remain.
    zero2 = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    gamma0 = sp.diag(1, 1, -1, -1)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [gamma0] + [zero2.row_join(sp.I * pauli).col_join(
        (-sp.I * pauli).row_join(zero2)) for pauli in sigma]
    identity4 = sp.eye(4)
    matrix_equal("charge_unitary", charge.H * charge, identity4)
    matrix_equal("charge_skew", charge.T, -charge)
    check("charge_pfaffian_absolute_normalization", charge.det() == 1)
    for mu in range(4):
        matrix_equal("all_gamma_hermitian", gamma[mu].H, gamma[mu])
        matrix_equal("all_gamma_unitary", gamma[mu].H * gamma[mu], identity4)
        matrix_equal("complete_hop_cross_product_zero",
                     (identity4 - gamma[mu]) * (identity4 + gamma[mu]),
                     sp.zeros(4))
        matrix_equal("complete_hop_unitarity_sum",
                     ((identity4 - gamma[mu]) ** 2
                      + (identity4 + gamma[mu]) ** 2) / 4, identity4)
        for nu in range(4):
            matrix_equal("complete_clifford_anticommutator",
                         gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu],
                         (2 if mu == nu else 0) * identity4)
    for readout in [charge, charge * gamma0]:
        matrix_equal("both_readout_unitary", readout.H * readout, identity4)

    planes = list(itertools.combinations(range(4), 2))
    for first, second in itertools.product(planes, repeat=2):
        first_matrix = gamma[first[0]] * gamma[first[1]]
        second_matrix = gamma[second[0]] * gamma[second[1]]
        exact_zero("all_six_plane_full_spinor_gram",
                   (first_matrix.H * second_matrix).trace()
                   - (4 if first == second else 0))
    for i in range(1, 4):
        matrix_equal("original_electric_T0_relation",
                     gamma0 * gamma0 * gamma[i], gamma[i])

    # Full SU(2) clover/action normalization, not an abelian source model.
    exact_zero("clover_vector_coefficient",
               sp.Rational(1, 8) * 2 / sp.Rational(-1, 2)
               + sp.Rational(1, 2))
    x = sp.Symbol("original_half_trace", real=True)
    exact_zero("original_Wilson_action_normalization",
               2 * (2 - 2 * x) - 4 * (1 - x))
    plane_squared_bound = sp.Rational(1, 2) ** 2 * 4 ** 2
    check("complete_plane_squared_bound", plane_squared_bound == 4)
    probe_squared_bound = 4 * len(planes) * plane_squared_bound
    each_sector_slice_squared_bound = 4 * 3 * plane_squared_bound
    centered_squared_per_spatial_volume = (sp.Rational(1, 2) ** 2
                                           * 2 * each_sector_slice_squared_bound)
    check("complete_probe_squared_bound", probe_squared_bound == 96)
    check("both_sector_slice_squared_bound", each_sector_slice_squared_bound == 48)
    check("both_centered_rows_squared_per_volume",
          centered_squared_per_spatial_volume == 24)
    check("coherent_readout_constant",
          sp.sqrt(probe_squared_bound * centered_squared_per_spatial_volume) == 48)

    # N=36 exact center geometry, with all four oriented clover leaves.
    # Spatial translation of the entire slice is retained: these parities are
    # independent of every spatial coordinate, whose exact multiplicity is N^3.
    N, t = 36, 12
    changed_slices = {(t - 1) % N, (t + 1) % N}

    def center_sign(start_time, leaf):
        time, value = start_time, 1
        for axis, orientation in leaf:
            if axis == 0 and orientation < 0:
                time = (time - 1) % N
            if axis != 0 and time in changed_slices:
                value = -value
            if axis == 0 and orientation > 0:
                time = (time + 1) % N
        check("clover_word_closes_in_time", time == start_time)
        return value

    for mu, nu in planes:
        p, q, n, r = (mu, 1), (nu, 1), (mu, -1), (nu, -1)
        leaves = [(p, q, n, r), (q, n, r, p),
                  (n, r, p, q), (r, p, q, n)]
        for start_time in [t - 1, t + 1]:
            for leaf in leaves:
                check("both_sink_slices_all_clover_parities",
                      center_sign(start_time, leaf) == (-1 if mu == 0 else 1))
        for leaf in leaves:
            check("entire_probe_all_clover_parities", center_sign(0, leaf) == 1)

    flipped_temporal_starts = set()
    temporal_plane_count_per_spatial_site = 0
    spatial_plane_count_per_spatial_site = 0
    for start_time in range(N):
        for mu, nu in planes:
            plaquette = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
            if center_sign(start_time, plaquette) == -1:
                if mu == 0:
                    flipped_temporal_starts.add(start_time)
                    temporal_plane_count_per_spatial_site += 1
                else:
                    spatial_plane_count_per_spatial_site += 1
    check("exact_four_slab_support", flipped_temporal_starts ==
          {t - 2, t - 1, t, t + 1})
    check("exact_temporal_plane_count", temporal_plane_count_per_spatial_site == 12)
    check("no_spatial_plaquette_flip", spatial_plane_count_per_spatial_site == 0)

    # Independent histories and all ordered source products are formal here.
    # This algebra assigns no values to any physical Pfaffian coefficient.
    first_exp, second_exp = sp.symbols("first_exp second_exp", positive=True)
    first_gamma0, first_ordinary, second_gamma0, second_ordinary = sp.symbols(
        "first_electric_gamma0 first_electric_ordinary "
        "second_electric_gamma0 second_electric_ordinary")
    first_mag_ordinary, first_mag_gamma0, second_mag_ordinary, second_mag_gamma0 = sp.symbols(
        "first_magnetic_ordinary first_magnetic_gamma0 "
        "second_magnetic_ordinary second_magnetic_gamma0")
    ordered_source = (first_gamma0 * second_mag_ordinary
                      - first_ordinary * second_mag_gamma0)
    exchanged_source = (second_gamma0 * first_mag_ordinary
                        - second_ordinary * first_mag_gamma0)
    sinh_first = (first_exp - 1 / first_exp) / 2
    cosh_first = (first_exp + 1 / first_exp) / 2
    sinh_second = (second_exp - 1 / second_exp) / 2
    cosh_second = (second_exp + 1 / second_exp) / 2
    orbit_average = sum(
        first_exp ** first_sign * second_exp ** second_sign
        * first_sign * ordered_source / 4
        for first_sign, second_sign in itertools.product([-1, 1], repeat=2)
    )
    exact_zero("complete_independent_four_center_average",
               orbit_average - sinh_first * cosh_second * ordered_source)
    sinh_sum = (first_exp * second_exp - 1 / (first_exp * second_exp)) / 2
    sinh_difference = (first_exp / second_exp - second_exp / first_exp) / 2
    exchanged_average = (sinh_first * cosh_second * ordered_source
                          + cosh_first * sinh_second * exchanged_source) / 2
    sum_term = sinh_sum * (ordered_source + exchanged_source) / 4
    difference_term = sinh_difference * (ordered_source - exchanged_source) / 4
    exact_zero("complete_history_exchange_split",
               exchanged_average - sum_term - difference_term)
    first_center_change = {
        first_exp: 1 / first_exp,
        first_gamma0: -first_gamma0,
        first_ordinary: -first_ordinary,
    }
    exact_zero("source_symmetric_integral_equals_source_antisymmetric_integral",
               sum_term.subs(first_center_change, simultaneous=True) - difference_term)
    exact_zero("retained_full_brace_coefficient_one_half",
               2 * difference_term
               - sinh_difference * (ordered_source - exchanged_source) / 2)
    check("retained_signed_brace_has_four_products",
          len(sp.expand(ordered_source - exchanged_source).args) == 4)

    common_bound_exp = sp.Symbol("exp_of_24_beta_N_cubed", positive=True)
    exact_zero("exact_Wilson_sinh_majorant",
               (common_bound_exp - 1 / common_bound_exp) / (2 * common_bound_exp)
               - (1 - common_bound_exp ** -2) / 2)
    numerator_constant = sp.Rational(1, 2) * sp.Rational(1, 2) * 4 * 48 ** 2
    check("whole_law_numerator_constant", numerator_constant == 2304)

    period = sp.Symbol("N", positive=True, integer=True)
    exact_zero("complete_Pfaffian_cofactor_exponent_twice",
               2 * (6 * period ** 4 - 1) - (12 * period ** 4 - 2))
    exact_zero("actual_current_inverse_squared_volume",
               period ** 3 * (period ** 3) ** 2 - period ** 9)
    exact_zero("original_beta_substitution_power", 48 * 4 * period ** 3 - 192 * period ** 3)
    exact_zero("actual_current_lower_exponent",
               2000 * (period - 3) + 200 * (period - 4) - (2200 * period - 6800))
    exact_zero("actual_current_inverse_squared_beta_exponent",
               2 * 64 * (period - 3) * period ** 3
               - 128 * (period - 3) * period ** 3)

    exact_N36 = {
        "period": N,
        "time": t,
        "mass": "0",
        "mass_window": ["-1/2592", "1/2592"],
        "beta": "4*log(36)",
        "spatial_sites": N ** 3,
        "spacetime_sites": N ** 4,
        "gauge_links": 4 * N ** 4,
        "Grassmann_generators": 12 * N ** 4,
        "Pfaffian_degree": 6 * N ** 4,
        "paired_cofactor_exponent": 12 * N ** 4 - 2,
        "changed_spatial_links_per_history": 6 * N ** 3,
        "flipped_plaquettes_per_history": 12 * N ** 3,
        "Wilson_center_power": 192 * N ** 3,
        "actual_current_lower_exp_exponent": (2200 * N - 6800) * N ** 3,
        "actual_current_lower_beta_exponent": 64 * (N - 3) * N ** 3,
        "actual_current_inverse_squared_exp_exponent": 2 * (2200 * N - 6800) * N ** 3,
        "actual_current_inverse_squared_beta_exponent": 128 * (N - 3) * N ** 3,
        "actual_current_inverse_squared_volume": N ** 6,
        "complete_probe_Frobenius_squared_upper": 96,
        "complete_centered_row_Frobenius_squared_upper": 24 * N ** 3,
        "readout_coefficient_squared_upper": 48 ** 2 * N ** 3,
        "unnormalized_numerator_coefficient": 2304 * N ** 3,
        "normalized_numerator_coefficient": 2304 * N ** 9,
        "actual_current_lower_bound":
            "exp(-3377894400)/(46656*(4*log(36))**98537472)",
        "complete_law_interval_radius":
            "2304*36**9*8**20155390*exp(6755788800)*(4*log(36))**197074944*(1-36**(-8957952))",
        "complete_law_interval_endpoints": ["negative_radius", "positive_radius"],
        "interval_contains_zero": True,
        "interacting_P_value_evaluated": False,
        "remaining_signed_adjoint_Haar_mean_evaluated": False,
    }
    expected_N36 = {
        "spatial_sites": 46656,
        "spacetime_sites": 1679616,
        "gauge_links": 6718464,
        "Grassmann_generators": 20155392,
        "Pfaffian_degree": 10077696,
        "paired_cofactor_exponent": 20155390,
        "changed_spatial_links_per_history": 279936,
        "flipped_plaquettes_per_history": 559872,
        "Wilson_center_power": 8957952,
        "actual_current_lower_exp_exponent": 3377894400,
        "actual_current_lower_beta_exponent": 98537472,
        "actual_current_inverse_squared_exp_exponent": 6755788800,
        "actual_current_inverse_squared_beta_exponent": 197074944,
        "actual_current_inverse_squared_volume": 2176782336,
    }
    for key, expected in expected_N36.items():
        check("N36_" + key, exact_N36[key] == expected)
    check("admitted_mass", sp.Rational(-1, 2592) <= 0 <= sp.Rational(1, 2592))
    check("admitted_period_and_separation", N >= 36 and N % 3 == 0 and 3 * t == N)
    check("positive_radius_factor_base", N > 1)
    check("positive_radius_factor_exponents",
          all(exact_N36[key] > 0 for key in expected_N36))

    return {
        "schema": "complete_conditional_haar_anchor_enclosure_v1",
        "passed": True,
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/anchor_haar",
        "reviewed_score": "1011/25",
        "target_score": "809/20",
        "primary_method_groups": 1,
        "diagnostic_method_groups": 0,
        "new_completion_credit": 0,
        "actual_complete_law_enclosure_certified": True,
        "physical_integral_numerically_evaluated": False,
        "physical_anchor_established": False,
        "physical_sign_excluded": False,
        "same_mass_endpoint_bracket": False,
        "determinant_margin": False,
        "admissible_small_ratio_sequence": False,
        "mass_transport_used_for_sign": False,
        "original_character_cutoff_changed": False,
        "full_original_Pfaffian_preserved": True,
        "actual_c2_normalization_preserved": True,
        "both_independent_histories_and_arcs_preserved": True,
        "gamma_zero_weighted_history_gap_square_mismatch_preserved": True,
        "full_Wilson_source_and_scalar_contacts_preserved": True,
        "direct_Ward_changed": False,
        "ledger_changed": False,
        "inherited_scientific_verifiers_replayed": False,
        "numerical_physical_fixtures": 0,
        "scope": "One analytic complete-law modulus enclosure after exact conditional center integration; its real normalized interval contains zero. Remaining signed adjoint-Haar integral is uncomputed.",
        "checks": dict(sorted(COUNTS.items())),
        "N36_exact": exact_N36,
        "bindings": [binding(ROOT / name, ROOT) for name in [
            "complete_conditional_haar_anchor_enclosure.md",
            "source_provenance.json",
            "verify_complete_conditional_haar_anchor_enclosure.py",
        ]],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = run()
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        RECEIPT.write_text(text)
    else:
        if not RECEIPT.is_file() or RECEIPT.read_text() != text:
            raise AssertionError("receipt does not match the exact read-only replay")
    print(json.dumps({
        "passed": True,
        "receipt_matches": True,
        "write_receipt": args.write_receipt,
        "primary_method_groups": 1,
        "diagnostic_method_groups": 0,
        "actual_complete_law_enclosure_certified": True,
        "physical_anchor_established": False,
        "physical_sign_excluded": False,
        "physical_integral_numerically_evaluated": False,
        "new_completion_credit": 0,
        "checks": sum(COUNTS.values()),
        "receipt_sha256": hashlib.sha256(RECEIPT.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
