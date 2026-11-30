#!/usr/bin/env python3
"""Complete longitudinal two-history algebra; no physical source assignment.

Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/longitudinal_rows.
One joined finite algebra method. All source symbols below denote complete
spinor contractions, not physical spinor coordinates or fitted currents.
"""
import argparse
from hashlib import sha1, sha256
from itertools import product
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
REPO = next(parent for parent in HERE.parents if (parent / "n1").is_dir())
INPUT_COMMIT = "af8a1738822ea8644907c49dd702af12c2b6bfbd"
INPUT_TREE = "79076ace0d981f7d9a7781f6158e2f14146f4d9a"
RECEIPT = HERE / "complete_longitudinal_spectral_covariance_receipt.json"


def digest(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": sha256(raw).hexdigest(),
            "git_blob": sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def zero(expression):
    assert sp.cancel(sp.expand(expression)) == 0


def inherited_inputs():
    registry = json.loads((HERE / "source_provenance.json").read_text())
    assert registry["input_commit"] == INPUT_COMMIT
    assert registry["input_tree"] == INPUT_TREE
    result = []
    for row in registry["sources"]:
        assert row["input_commit"] == INPUT_COMMIT
        observed = digest(REPO / row["repository_path"])
        assert all(observed[key] == row[key] for key in observed), row["repository_path"]
        result.append({"repository_path": row["repository_path"], **observed})
    return result


def complete_two_history_identities():
    count = 3
    folded_coefficient = sp.symbols("folded_coefficient_1:4", nonzero=True)
    centered_difference = sp.symbols("sinh_gap_1:4", nonzero=True)
    thermal_sinh = sp.symbols("thermal_sinh_1:4", nonzero=True)
    thermal_cosh = sp.symbols("thermal_cosh_1:4", nonzero=True)
    complete_norm = sp.symbols("complete_current_norm_squared_1:4", nonzero=True)
    gamma_current = sp.symbols("complete_gamma_current_1:4", real=True)
    electric_mixed = sp.symbols("complete_electric_mixed_1:4", real=True)
    gamma_electric_mixed = sp.symbols("complete_gamma_electric_mixed_1:4", real=True)
    equal_gap_current = sp.Symbol("complete_equal_gap_current_weight", nonnegative=True)
    polynomial_filter = sp.symbols("complete_polynomial_filter_1:4", real=True)

    # These independent formal contractions encode whole source marks.
    # No value is assigned to any physical spectrum or physical source.
    original_c2 = (sum(folded_coefficient[i]*thermal_cosh[i]*complete_norm[i]
                      for i in range(count)) + equal_gap_current)
    original_Gplus = sum(folded_coefficient[i]*centered_difference[i]
                         *thermal_sinh[i]*complete_norm[i] for i in range(count))
    original_derivative_c1 = sum(folded_coefficient[i]*centered_difference[i]
                                *thermal_cosh[i]*gamma_current[i]
                                for i in range(count))
    original_tau1 = -sum(folded_coefficient[i]*centered_difference[i]
                         *thermal_sinh[i]*electric_mixed[i] for i in range(count))
    original_tau2 = sum(folded_coefficient[i]*centered_difference[i]
                        *thermal_cosh[i]*gamma_electric_mixed[i]
                        for i in range(count))
    original_numerator_over_Z_squared = (
        original_Gplus*original_tau2 + original_derivative_c1*original_tau1)

    exchanged_complete_sum = sum(
        folded_coefficient[i]*folded_coefficient[j]
        *centered_difference[i]*centered_difference[j]
        *thermal_sinh[i]*thermal_cosh[j]
        *(complete_norm[i]*gamma_electric_mixed[j]
          -electric_mixed[i]*gamma_current[j])
        for i in range(count) for j in range(count))
    zero(original_numerator_over_Z_squared-exchanged_complete_sum)

    # Equation (4) retains every diagonal and every ordered off-diagonal pair.
    nonsingular_complete_sum = sum(
        folded_coefficient[i]*folded_coefficient[j]
        *centered_difference[i]*centered_difference[j]
        *thermal_cosh[i]*thermal_cosh[j]/2
        *(thermal_sinh[i]/thermal_cosh[i]
          *(complete_norm[i]*gamma_electric_mixed[j]
            -electric_mixed[i]*gamma_current[j])
          +thermal_sinh[j]/thermal_cosh[j]
          *(complete_norm[j]*gamma_electric_mixed[i]
            -electric_mixed[j]*gamma_current[i]))
        for i in range(count) for j in range(count))
    zero(original_numerator_over_Z_squared-nonsingular_complete_sum)

    c2_weights = [folded_coefficient[i]*thermal_cosh[i]*complete_norm[i]/original_c2
                  for i in range(count)]
    zero(sum(c2_weights)+equal_gap_current/original_c2-1)
    c2_weighted_complete_sum = sum(
        c2_weights[i]*c2_weights[j]
        *centered_difference[i]*centered_difference[j]/2
        *(thermal_sinh[i]/thermal_cosh[i]
          *(gamma_electric_mixed[j]/complete_norm[j]
            -electric_mixed[i]*gamma_current[j]
             /(complete_norm[i]*complete_norm[j]))
          +thermal_sinh[j]/thermal_cosh[j]
          *(gamma_electric_mixed[i]/complete_norm[i]
            -electric_mixed[j]*gamma_current[i]
             /(complete_norm[j]*complete_norm[i])))
        for i in range(count) for j in range(count))
    zero(c2_weighted_complete_sum*original_c2**2
         -original_numerator_over_Z_squared)

    derivative_weights = [folded_coefficient[i]*centered_difference[i]
                          *thermal_sinh[i]*complete_norm[i]/original_Gplus
                          for i in range(count)]
    zero(sum(derivative_weights)-1)
    actual_gamma_weight = [
        thermal_cosh[i]*gamma_current[i]/(thermal_sinh[i]*complete_norm[i])
        for i in range(count)]
    electric_fraction = [electric_mixed[i]/complete_norm[i] for i in range(count)]
    gamma_mean = sum(derivative_weights[i]*actual_gamma_weight[i]
                     for i in range(count))
    electric_mean = sum(derivative_weights[i]*electric_fraction[i]
                        for i in range(count))
    mixed_mean = sum(derivative_weights[i]*actual_gamma_weight[i]*electric_fraction[i]
                     for i in range(count))
    covariance = mixed_mean-gamma_mean*electric_mean
    complete_local_defect = sum(
        derivative_weights[i]*thermal_cosh[i]/thermal_sinh[i]
        *(gamma_electric_mixed[i]/complete_norm[i]
          -gamma_current[i]*electric_mixed[i]/complete_norm[i]**2)
        for i in range(count))
    zero(original_Gplus**2*(covariance+complete_local_defect)
         -original_numerator_over_Z_squared)
    zero(gamma_mean*original_Gplus-original_derivative_c1)
    zero(electric_mean*original_Gplus+original_tau1)

    parity_cases = []
    for signs in product((-1, 1), repeat=count):
        complete_parity_relations = {
            gamma_current[i]: signs[i]*complete_norm[i] for i in range(count)}
        complete_parity_relations.update({
            gamma_electric_mixed[i]: signs[i]*electric_mixed[i] for i in range(count)})
        zero(complete_local_defect.subs(complete_parity_relations))
        parity_antisymmetric = sum(
            folded_coefficient[i]*folded_coefficient[j]
            *centered_difference[i]*centered_difference[j]/2
            *(signs[j]*thermal_sinh[i]*thermal_cosh[j]
              -signs[i]*thermal_sinh[j]*thermal_cosh[i])
            *(complete_norm[i]*electric_mixed[j]-complete_norm[j]*electric_mixed[i])
            for i in range(count) for j in range(count))
        zero(original_numerator_over_Z_squared.subs(complete_parity_relations)
             -parity_antisymmetric)
        zero(original_Gplus**2*covariance.subs(complete_parity_relations)
             -parity_antisymmetric)
        parity_cases.append(list(signs))

    original_mismatch = sum(
        folded_coefficient[i]*folded_coefficient[j]
        *centered_difference[i]*centered_difference[j]
        *thermal_sinh[i]*thermal_cosh[j]
        *complete_norm[i]*gamma_current[j]
        *(polynomial_filter[j]-polynomial_filter[i])
        for i in range(count) for j in range(count))
    antisymmetric_mismatch = sum(
        folded_coefficient[i]*folded_coefficient[j]
        *centered_difference[i]*centered_difference[j]/2
        *(polynomial_filter[j]-polynomial_filter[i])
        *(thermal_sinh[i]*thermal_cosh[j]*complete_norm[i]*gamma_current[j]
          -thermal_sinh[j]*thermal_cosh[i]*complete_norm[j]*gamma_current[i])
        for i in range(count) for j in range(count))
    zero(original_mismatch-antisymmetric_mismatch)
    polynomial_mean = sum(derivative_weights[i]*polynomial_filter[i]
                           for i in range(count))
    polynomial_mixed_mean = sum(
        derivative_weights[i]*actual_gamma_weight[i]*polynomial_filter[i]
        for i in range(count))
    zero(original_mismatch-original_Gplus**2
         *(polynomial_mixed_mean-gamma_mean*polynomial_mean))
    zero(original_mismatch.subs({polynomial_filter[i]: 1 for i in range(count)}))

    # A zero current gives zero complete mixed products; the nondivided
    # pair expression then vanishes without constraining the electric norm.
    for first in (0, 1):
        pair = (
            thermal_sinh[0]*thermal_cosh[1]
            *(complete_norm[0]*gamma_electric_mixed[1]
              -electric_mixed[0]*gamma_current[1])
            +thermal_sinh[1]*thermal_cosh[0]
            *(complete_norm[1]*gamma_electric_mixed[0]
              -electric_mixed[1]*gamma_current[0]))
        zero(pair.subs({complete_norm[first]: 0, gamma_current[first]: 0,
                        electric_mixed[first]: 0, gamma_electric_mixed[first]: 0}))

    original_c1 = sp.Symbol("original_c1", real=True)
    original_W = original_c1*original_derivative_c1+original_c2*original_Gplus
    original_delta = original_c1*original_tau2-original_c2*original_tau1
    zero(original_delta-original_W*(-original_tau1)/original_Gplus
         -original_c1*original_numerator_over_Z_squared/original_Gplus)
    zero((original_delta
          -original_W*electric_mean
          -original_c1*original_Gplus*(covariance+complete_local_defect))
         *original_Gplus)

    return {
        "independent_formal_complete_transitions": count,
        "ordered_history_pairs": count**2,
        "complete_source_contractions_only": True,
        "original_c2_includes_independent_equal_gap_weight": True,
        "original_c2_weight_sum": "1",
        "generic_antisymmetrization_and_nonsingular_kernel": True,
        "complete_local_gamma_covariance_retained": True,
        "complete_parity_sign_assignments": parity_cases,
        "all_four_history_sign_channels_retained": True,
        "original_Gplus_over_c2_factor_retained": True,
        "weighted_polynomial_mismatch_is_distinct_covariance": True,
        "both_current_zero_continuations_checked": True,
        "same_mass_determinant_identity_off_zero": True,
        "physical_sign_or_margin_assigned": False,
    }


def both_arcs_and_parity_kernels():
    geometric_mean_1, geometric_mean_2 = sp.symbols(
        "transfer_geometric_mean_1 transfer_geometric_mean_2", positive=True)
    gap_1, gap_2 = sp.symbols("formal_half_gap_exponential_1 formal_half_gap_exponential_2",
                            positive=True)
    records = []
    for period in (36, 39):
        time = period//3
        arcs = []
        for geometric_mean, gap in ((geometric_mean_1, gap_1),
                                    (geometric_mean_2, gap_2)):
            transfer_r = geometric_mean*gap
            transfer_s = geometric_mean/gap
            first_arc = transfer_r**(period-time-2)*transfer_s**(time-2)
            second_arc = transfer_s**(period-time-2)*transfer_r**(time-2)
            thermal_sinh = (gap**time-gap**(-time))/2
            thermal_cosh = (gap**time+gap**(-time))/2
            zero(first_arc+second_arc-2*geometric_mean**(period-4)*thermal_cosh)
            zero(first_arc-second_arc-2*geometric_mean**(period-4)*thermal_sinh)
            neighboring_positive = (transfer_r**(period-time-3)*transfer_s**(time-1)
                                    +transfer_s**(period-time-3)*transfer_r**(time-1))
            neighboring_negative = (transfer_r**(period-time-1)*transfer_s**(time-3)
                                    +transfer_s**(period-time-1)*transfer_r**(time-3))
            zero(-(neighboring_positive-neighboring_negative)/2
                 -2*geometric_mean**(period-4)
                 *((gap**2-gap**(-2))/2)*thermal_sinh)
            zero((transfer_r-transfer_s)**2
                 -4*transfer_r*transfer_s*((gap-gap**(-1))/2)**2)
            arcs.append({"first_arc_powers":[period-time-2,time-2],
                         "second_arc_powers":[time-2,period-time-2],
                         "both_arcs_total_original_length": period})

        sinh_1 = (gap_1**time-gap_1**(-time))/2
        cosh_1 = (gap_1**time+gap_1**(-time))/2
        sinh_2 = (gap_2**time-gap_2**(-time))/2
        cosh_2 = (gap_2**time+gap_2**(-time))/2
        sum_gap = ((gap_1*gap_2)**time-(gap_1*gap_2)**(-time))/2
        difference_gap = ((gap_1/gap_2)**time-(gap_1/gap_2)**(-time))/2
        zero(2*sinh_1*cosh_2-sum_gap-difference_gap)
        zero(2*sinh_2*cosh_1-sum_gap+difference_gap)
        channels=[]
        for sign_1, sign_2 in product((-1, 1), repeat=2):
            kernel=sign_2*sinh_1*cosh_2-sign_1*sinh_2*cosh_1
            expected=sign_1*difference_gap if sign_1==sign_2 else sign_2*sum_gap
            zero(kernel-expected)
            equal_gap_kernel=sp.expand(kernel.subs(gap_2,gap_1))
            if sign_1==sign_2:
                zero(equal_gap_kernel)
            else:
                zero(equal_gap_kernel-sign_2*(gap_1**(2*time)-gap_1**(-2*time))/2)
            channels.append({"first_gamma_sign":sign_1,"second_gamma_sign":sign_2,
                             "exact_channel":"difference" if sign_1==sign_2 else "sum",
                             "channel_sign":sign_1 if sign_1==sign_2 else sign_2,
                             "equal_positive_gap_factor_vanishes":sign_1==sign_2})
        # At zero gap the original-c2 weight is present, while every
        # numerator derivative multiplier vanishes.
        zero(((gap_1**2-gap_1**(-2))/2).subs(gap_1,1))
        zero(cosh_1.subs(gap_1,1)-1)
        zero(sinh_1.subs(gap_1,1))
        records.append({"N":period,"t":time,"independent_histories":arcs,
                        "complete_parity_channels":channels,
                        "equal_gap_current_weight_retained":True,
                        "centered_difference_is_sinh_gap":True,
                        "polynomial_contains_geometric_mean":True})
    return records


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true",
                        help="write the deterministic exact algebra receipt")
    args=parser.parse_args()
    result={
        "author":"ChatGPT, GPT-6 Astra Pro, /root/longitudinal_rows",
        "human_operator":"Li Botao",
        "input_commit":INPUT_COMMIT,
        "input_tree":INPUT_TREE,
        "primary_scientific_method_groups":1,
        "diagnostic_method_groups":0,
        "new_completion_credit":0,
        "scope":"finite exact complete-contraction algebra; no physical signed evaluation",
        "sources":inherited_inputs(),
        "complete_history_algebra":complete_two_history_identities(),
        "both_arc_Laurent_identities":both_arcs_and_parity_kernels(),
        "physical_parity_theorem_is_separate_dependency":True,
        "original_pfaffian_contacts_and_physical_normalization_unchanged":True,
        "direct_Ward_and_ledger_changed":False,
        "artifacts":{
            "complete_longitudinal_spectral_covariance.md":
                digest(HERE/"complete_longitudinal_spectral_covariance.md"),
            "verify_complete_longitudinal_spectral_covariance.py":digest(Path(__file__)),
            "source_provenance.json":digest(HERE/"source_provenance.json")
        }
    }
    if args.write:
        RECEIPT.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
    else:
        assert json.loads(RECEIPT.read_text())==result, "receipt differs from exact replay"
    print(json.dumps({"status":"PASS","receipt":RECEIPT.name,
                      "mode":"write" if args.write else "replay",
                      "primary_scientific_method_groups":1,
                      "physical_signed_margin_certified":False,
                      "new_completion_credit":0},indent=2))


if __name__=="__main__":
    main()

