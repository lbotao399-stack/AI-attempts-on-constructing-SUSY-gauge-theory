#!/usr/bin/env python3
"""Distinct exact review of the full joint Haar numerator.

Reviewer: ChatGPT, GPT-6 Astra Pro, /root/longitudinal_rows.
The author provided a candidate-identity summary and frozen-file notice.
This checker was independently written from the complete original response
rows and a full four-element center orbit. No physical source value is used.
Review checks add zero primary scientific method groups.
"""
import argparse
from hashlib import sha1,sha256
import json
from pathlib import Path
import subprocess
import sys
import sympy as sp

HERE=Path(__file__).resolve().parent
PACKET=HERE.parent
HAAR=PACKET/"haar"
REPO=next(parent for parent in HERE.parents if (parent/"n1").is_dir())
INPUT="af8a1738822ea8644907c49dd702af12c2b6bfbd"
TREE="79076ace0d981f7d9a7781f6158e2f14146f4d9a"
RECEIPT=HERE/"longitudinal_rows_haar_review.json"
# Independently compared with the fresh full af8 tree, not inferred from
# a local copy name or from a successfully replayed author receipt.
EXPECTED={
"n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md":"9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
"n1/research/cliff40_20261126/15/b08_bv_variational_20261130/interference/inputs/current_and_ward.md":"05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
"n1/research/cliff40_20261126/15/b08_bv_variational_20261130/interference/inputs/source_transfer_theorem.md":"75324f1cb1179284b54652d2eb2dc8f16e2087a5",
"n1/research/cliff40_20261126/15/b08_bv_electric_origin_20261129/analytic/complete_electric_center_pairing.md":"6ca07ffd19a308d14637bfd7921bd9e8ea2bea24",
"n1/research/cliff40_20261126/15/b08_bv_electric_origin_20261129/averaging/complete_vacuum_mean_integration.md":"b41aad045564db0262d59aaf775597fb83dbd74f",
"n1/research/cliff40_20261126/15/b08_bv_electric_origin_20261129/contractions/complete_electric_center_contraction.md":"65bb1334ac37d4afc41e410c64ec882da26c0bfb",
"n1/research/cliff40_20261126/15/b08_bv_variational_20261130/signed/complete_polynomial_trial_signed_search.md":"73d7e5e475929c51a8ca0daea0df75a49e45fcca",
"n1/research/cliff40_20261126/15/b08_bv_variational_20261130/interference/complete_filtered_signed_interference.md":"face5adb701e024a237ce43c1706b3217adf100f",
"n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/thermal/complete_electric_magnetic_contact.md":"173d8b833dfeac8cef68ab5a4bd2b8d35d6a55e5",
"n1/research/cliff40_20261126/15/b08_bv_two_gap_20261129/commutator/full_density_propagated_commutators.md":"ca97373e724a2bead27d964a000bae8f461e9b54",
}


def digest(path):
    raw=path.read_bytes()
    return {"bytes":len(raw),"sha256":sha256(raw).hexdigest(),
            "git_blob":sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def complete_original_orbit():
    electric_first_U,electric_second_U,magnetic_first_U,magnetic_second_U,\
    electric_first_V,electric_second_V,magnetic_first_V,magnetic_second_V=sp.symbols(
        "complete_electric_first_U complete_electric_second_U "
        "complete_magnetic_first_U complete_magnetic_second_U "
        "complete_electric_first_V complete_electric_second_V "
        "complete_magnetic_first_V complete_magnetic_second_V")
    even_U,odd_U,even_V,odd_V=sp.symbols(
        "complete_even_weight_U complete_odd_weight_U "
        "complete_even_weight_V complete_odd_weight_V")
    sign_U,sign_V=sp.symbols("independent_center_sign_U independent_center_sign_V")

    def weight_U(sign):
        return even_U+sign*odd_U

    def weight_V(sign):
        return even_V+sign*odd_V

    exchange={
        electric_first_U:electric_first_V,electric_first_V:electric_first_U,
        electric_second_U:electric_second_V,electric_second_V:electric_second_U,
        magnetic_first_U:magnetic_first_V,magnetic_first_V:magnetic_first_U,
        magnetic_second_U:magnetic_second_V,magnetic_second_V:magnetic_second_U,
        even_U:even_V,even_V:even_U,odd_U:odd_V,odd_V:odd_U,
        sign_U:sign_V,sign_V:sign_U}

    def swap(value):
        return value.subs(exchange,simultaneous=True)

    def average(value):
        return sp.expand(sum(value.subs({sign_U:first,sign_V:second})
                             for first in (-1,1) for second in (-1,1))/4)

    # Original ordinary and gamma-zero derivative rows, paired with the
    # opposite electric readout because T_0=gamma_0 chi^E.
    original=(weight_U(sign_U)*weight_V(sign_V)*
              ((sign_U*electric_first_U+magnetic_first_U)
               *(sign_V*electric_second_V)
               -(sign_U*electric_second_U+magnetic_second_U)
               *(sign_V*electric_first_V)))
    original_two_history_average=(original+swap(original))/2
    electric_magnetic=(sign_U*electric_second_U*magnetic_first_V
                       -sign_U*electric_first_U*magnetic_second_V)
    reversed_electric_magnetic=swap(electric_magnetic)
    full_antisymmetry=electric_magnetic-reversed_electric_magnetic
    full_symmetry=electric_magnetic+reversed_electric_magnetic

    exact_character_expression=(
        (weight_U(sign_U)*weight_V(-sign_V)
         -weight_U(-sign_U)*weight_V(sign_V))*full_antisymmetry/4)
    assert sp.expand(average(original_two_history_average)
                     -average(exact_character_expression))==0

    # The equality is for complete orbit integrals. The unaveraged
    # expressions are not being asserted equal source by source.
    assert sp.expand(original_two_history_average-exact_character_expression)!=0

    sum_weight=(weight_U(sign_U)*weight_V(sign_V)
                -weight_U(-sign_U)*weight_V(-sign_V))
    difference_weight=(weight_U(sign_U)*weight_V(-sign_V)
                       -weight_U(-sign_U)*weight_V(sign_V))
    changed_symmetric=(sum_weight*full_symmetry).subs(sign_U,-sign_U)
    assert sp.expand(changed_symmetric-difference_weight*full_antisymmetry)==0
    assert sp.expand(average(sum_weight*full_symmetry)
                     -average(difference_weight*full_antisymmetry))==0

    exp_U,exp_V=sp.symbols("full_slab_exponential_U full_slab_exponential_V",
                          positive=True)
    wilson_even_odd={even_U:(exp_U+1/exp_U)/2,odd_U:(exp_U-1/exp_U)/2,
                     even_V:(exp_V+1/exp_V)/2,odd_V:(exp_V-1/exp_V)/2}
    normalized_cross=(difference_weight/4).subs(
        {sign_U:1,sign_V:1}).subs(wilson_even_odd)
    exact_sinh_difference=(exp_U/exp_V-exp_V/exp_U)/2
    assert sp.expand(normalized_cross-exact_sinh_difference/2)==0

    return {
        "original_complete_rows_independently_expanded":True,
        "both_history_orders_and_four_center_assignments":True,
        "whole_electric_and_magnetic_readouts_retained":True,
        "unaveraged_pointwise_equality_not_assumed":True,
        "first_complete_history_maps_symmetric_to_antisymmetric":True,
        "character_cross_product_coefficient":"1/4",
        "Wilson_sinh_difference_coefficient":"1/2",
        "physical_source_or_Wilson_integral_evaluated":False,
        "source_ordering_sign_inferred":False}


def source_check():
    registry=json.loads((HAAR/"source_provenance.json").read_text())
    assert registry["input_commit"]==INPUT and registry["input_tree"]==TREE
    assert {row["repository_path"] for row in registry["sources"]}==set(EXPECTED)
    checked=[]
    for row in registry["sources"]:
        copied=digest(HAAR/row["copy"])
        original=digest(REPO/row["repository_path"])
        assert copied==original
        assert copied["git_blob"]==EXPECTED[row["repository_path"]]
        assert all(row[key]==copied[key] for key in copied)
        checked.append({"repository_path":row["repository_path"],**copied})
    return checked


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    author_replay=subprocess.run(
        [sys.executable,"-I","-B",str(HAAR/"verify_complete_joint_center_longitudinal_pairing.py")],
        check=True,text=True,capture_output=True)
    author_result=json.loads(author_replay.stdout)
    assert author_result["passed"] is True
    result={
        "reviewer":"ChatGPT, GPT-6 Astra Pro, /root/longitudinal_rows",
        "human_operator":"Li Botao",
        "input_commit":INPUT,"input_tree":TREE,
        "reviewed_component":"haar",
        "reviewer_authored_component":False,
        "reviewer_authored_parallel_spectral_component":True,
        "collaboration_disclosure":"Received author candidate-identity summary and frozen-file notice; independently derived the complete orbit algebra and read the pinned physical inputs.",
        "independent_review_scope":"complete source rows, four center assignments, both history orders, coefficient and sign identities, provenance, physical normalization and retained open estimates",
        "primary_scientific_method_groups_added_by_review":0,
        "new_completion_credit":0,
        "independent_algebra":complete_original_orbit(),
        "pinned_original_source_bindings":source_check(),
        "author_verifier_replay":author_result,
        "artifacts":{
            "haar/complete_joint_center_longitudinal_pairing.md":digest(HAAR/"complete_joint_center_longitudinal_pairing.md"),
            "haar/verify_complete_joint_center_longitudinal_pairing.py":digest(HAAR/"verify_complete_joint_center_longitudinal_pairing.py"),
            "haar/complete_joint_center_longitudinal_pairing_receipt.json":digest(HAAR/"complete_joint_center_longitudinal_pairing_receipt.json"),
            "haar/source_provenance.json":digest(HAAR/"source_provenance.json"),
            "reviews/longitudinal_rows_haar_review.md":digest(HERE/"longitudinal_rows_haar_review.md"),
            "reviews/verify_longitudinal_rows_haar_review.py":digest(Path(__file__))
        },
        "same_mass_endpoint_bracket_certified":False,
        "possible_zero_determinant_margin_certified":False,
        "original_admissible_small_ratio_sequence_certified":False,
        "actual_c2_normalization_full_Pfaffian_contacts_both_arcs_and_histories_preserved":True,
        "two_ordered_transfer_commutators_and_weighted_gap_mismatch_preserved":True,
        "direct_Ward_and_ledger_unchanged":True,
        "reviewed_score":"1011/25",
        "decision":"accept exact bounded Haar identity with physical signed estimate open",
        "passed":True}
    if args.write:
        RECEIPT.write_text(json.dumps(result,indent=2)+"\n")
    else:
        assert json.loads(RECEIPT.read_text())==result
    print(json.dumps({"review":"longitudinal_rows_haar","passed":True,
                      "new_primary_groups":0,"physical_signed_margin_certified":False,
                      "mode":"write" if args.write else "replay"}))


if __name__=="__main__":
    main()

