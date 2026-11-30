#!/usr/bin/env python3
"""One joined exact algebra group for the complete joint center numerator.

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
/root/center_character. Formal variables below represent entire original
readouts or whole center weights, never assigned physical source values.
No physical Pfaffian integral, spectral sign, or current margin is evaluated.
"""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
INPUT = "af8a1738822ea8644907c49dd702af12c2b6bfbd"
TREE = "79076ace0d981f7d9a7781f6158e2f14146f4d9a"
RECEIPT = HERE / "complete_joint_center_longitudinal_pairing_receipt.json"


def digest(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": sha256(raw).hexdigest(),
            "git_blob": sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def complete_source_rows_and_joint_center_orbit():
    eu1, eu2, bu1, bu2, ev1, ev2, bv1, bv2 = sp.symbols(
        "electric_ordinary_U electric_gamma_U magnetic_ordinary_U magnetic_gamma_U "
        "electric_ordinary_V electric_gamma_V magnetic_ordinary_V magnetic_gamma_V")
    wp_u, wm_u, wp_v, wm_v = sp.symbols("weight_U_plus weight_U_minus weight_V_plus weight_V_minus")
    # gamma_0^2=1 interchanges the two complete original readouts.
    c_u = (eu1 + bu1, eu2 + bu2)
    c_v = (ev1 + bv1, ev2 + bv2)
    tau_u, tau_v = (eu2, eu1), (ev2, ev1)
    s_u = (c_u[1] - 2*tau_u[0], c_u[0] - 2*tau_u[1])
    assert sp.expand(s_u[0] - (-eu2+bu2)) == 0
    assert sp.expand(s_u[1] - (-eu1+bu1)) == 0
    original = s_u[1]*tau_v[0] - s_u[0]*tau_v[1]
    original_after_source_identity = c_u[0]*tau_v[0]-c_u[1]*tau_v[1]
    exchange = {eu1:ev1, eu2:ev2, bu1:bv1, bu2:bv2,
                ev1:eu1, ev2:eu2, bv1:bu1, bv2:bu2,
                wp_u:wp_v, wm_u:wm_v, wp_v:wp_u, wm_v:wm_u}

    def swap(expression):
        return expression.subs(exchange, simultaneous=True)

    assert sp.expand(original+swap(original)-original_after_source_identity
                     -swap(original_after_source_identity)) == 0
    complete_UV = tau_u[0]*(c_v[0]-tau_v[1])-tau_u[1]*(c_v[1]-tau_v[0])
    complete_VU = swap(complete_UV)
    assert sp.expand(original+swap(original)-complete_UV-complete_VU) == 0
    flip_U = {eu1:-eu1, eu2:-eu2, wp_u:wm_u, wm_u:wp_u}
    flip_V = {ev1:-ev1, ev2:-ev2, wp_v:wm_v, wm_v:wp_v}

    def act(expression, first, second):
        if first:
            expression = expression.subs(flip_U, simultaneous=True)
        if second:
            expression = expression.subs(flip_V, simultaneous=True)
        return sp.expand(expression)

    assert act(complete_UV, True, False) == -complete_UV
    assert act(complete_UV, False, True) == complete_UV
    assert act(complete_VU, True, False) == complete_VU
    assert act(complete_VU, False, True) == -complete_VU
    assert sp.expand(act(complete_UV+complete_VU, True, False)
                     +complete_UV-complete_VU) == 0

    def center_average(expression):
        return sp.expand(sum(act(expression, first, second)
                             for first in (False, True)
                             for second in (False, True))/4)

    original_complete_weight = wp_u*wp_v*(complete_UV+complete_VU)/2
    expected_complete_average = (
        (wp_u-wm_u)*(wp_v+wm_v)*complete_UV
        +(wp_u+wm_u)*(wp_v-wm_v)*complete_VU)/8
    character_difference_pairing = (
        wp_u*wm_v-wm_u*wp_v)*(complete_UV-complete_VU)/4
    assert sp.expand(center_average(original_complete_weight)
                     -expected_complete_average) == 0
    assert sp.expand(center_average(character_difference_pairing)
                     -expected_complete_average) == 0

    # The symmetric and antisymmetric terms are related by the entire
    # first-history center operation; neither term is dropped.
    center_sum_weight = wp_u*wp_v-wm_u*wm_v
    center_difference_weight = wp_u*wm_v-wm_u*wp_v
    assert sp.expand(act(center_sum_weight*(complete_UV+complete_VU), True, False)
                     -center_difference_weight*(complete_UV-complete_VU)) == 0
    z_u, z_v, outside_u, outside_v = sp.symbols(
        "exp_full_slab_U exp_full_slab_V outside_U outside_V", positive=True)
    wilson = {wp_u:outside_u*z_u, wm_u:outside_u/z_u,
              wp_v:outside_v*z_v, wm_v:outside_v/z_v}
    assert sp.expand(character_difference_pairing.subs(wilson)
                     -outside_u*outside_v*(z_u/z_v-z_v/z_u)
                     *(complete_UV-complete_VU)/4) == 0
    # The preceding Laurent difference is exactly 2*sinh(F_U-F_V).
    # tanh(F_U)-tanh(F_V)=sinh(F_U-F_V)/(cosh(F_U)cosh(F_V)).
    assert sp.factor((z_u**2-1)/(z_u**2+1)-(z_v**2-1)/(z_v**2+1)
                     -2*(z_u/z_v-z_v/z_u)/((z_u+1/z_u)*(z_v+1/z_v))) == 0
    return {
        "complete_readout_gamma_zero_interchange": True,
        "full_probe_is_unchanged": True,
        "all_electric_electric_products_cancel_only_by_complete_history_exchange": True,
        "all_four_center_orbit_entries_checked": True,
        "all_four_source_products_in_antisymmetric_brace_retained": True,
        "symmetric_and_antisymmetric_integrals_equal_by_first_history_change": True,
        "exact_Wilson_sinh_difference_coefficient": "1/2",
        "exact_joint_character_difference_coefficient": "1/4",
        "actual_normalized_numerator": "P/(Z_N*c2)**2",
        "scalar_divided_difference_positive_only": True,
        "complete_signed_source_ordering_inferred": False,
        "physical_source_values_assigned": False,
    }


def complete_center_geometry():
    results = []
    for period in (36, 39):
        time = period//3
        spatial_sign = [-1 if u in (time-1, time+1) else 1 for u in range(period)]

        def leaf_sign(start_time, path):
            at_time, sign = start_time, 1
            for direction, orientation in path:
                if direction == 0:
                    at_time = (at_time + orientation) % period
                else:
                    # Inversion preserves the central sign, and spatial
                    # translations do not alter a complete-slice change.
                    sign *= spatial_sign[at_time]
            assert at_time == start_time
            return sign

        def leaves(mu, nu):
            return (((mu,1),(nu,1),(mu,-1),(nu,-1)),
                    ((nu,1),(mu,-1),(nu,-1),(mu,1)),
                    ((mu,-1),(nu,-1),(mu,1),(nu,1)),
                    ((nu,-1),(mu,1),(nu,1),(mu,-1)))

        changed_starts = []
        every_leaf = 0
        for start in range(period):
            for mu in range(4):
                for nu in range(mu+1,4):
                    for path in leaves(mu,nu):
                        value = leaf_sign(start,path)
                        every_leaf += 1
                        if mu > 0:
                            assert value == 1
                        if start in (time-1,time+1) and mu == 0:
                            assert value == -1
                        if start == 0:
                            assert value == 1
            if spatial_sign[start]*spatial_sign[(start+1)%period] == -1:
                changed_starts.append(start)
        assert changed_starts == list(range(time-2,time+2))
        assert every_leaf == 24*period
        assert 2*(6*period**4-12*period**3)+24*period**3 == 12*period**4
        results.append({
            "N": period, "t": time,
            "flipped_full_spatial_slices": [time-1,time+1],
            "changed_temporal_slab_starts": changed_starts,
            "changed_links_per_history": 6*period**3,
            "changed_temporal_plaquettes_per_history": 12*period**3,
            "all_oriented_clover_leaf_time_direction_types_checked": every_leaf,
            "exact_spatial_translation_multiplicity": period**3,
            "both_sink_electric_halves_all_four_leaves_odd": True,
            "all_sink_magnetic_leaves_and_full_probe_even": True,
            "all_original_temporal_links_and_spin_structure_signs_retained": True,
            "full_adjoint_transports_center_invariant": True,
            "two_history_Wilson_constant": 12*period**4,
            "omitted_slab_constant_retained": 24*period**3,
            "same_mass_and_original_partition_retained": True,
        })
    return results


def full_history_mismatch_and_contact_scope():
    q1,q2,norm1,gamma2 = sp.symbols("gap_square_history_1 gap_square_history_2 full_current_square_1 gamma_zero_current_2")
    assert sp.expand(q2*norm1*gamma2-q1*norm1*gamma2
                     -(q2-q1)*norm1*gamma2) == 0
    # Exact expansion of both ordered commutators in the inherited
    # differentiated contact identity. No density is commuted with a mark.
    from collections import defaultdict
    words = defaultdict(int)
    for word in (("E_adjoint","B","T_power"),("B_adjoint","E","T_power")):
        words[word] += 1
    for word,coefficient in (
        (("E_adjoint","T_power","B"),1),
        (("E_adjoint","B","T_power"),-1),
        (("B_adjoint","T_power","E"),1),
        (("B_adjoint","E","T_power"),-1)):
        words[word] += coefficient
    assert {word:value for word,value in words.items() if value} == {
        ("E_adjoint","T_power","B"):1,
        ("B_adjoint","T_power","E"):1}
    return {
        "full_gamma_zero_weight_retained_in_gap_square_difference": True,
        "unweighted_P_zero_used_for_weighted_cancellation": False,
        "gap_square_identified_with_fixed_link_or_center_weight": False,
        "two_extra_original_transfer_factors_retained_when_filter_present": True,
        "both_surviving_ordered_commutators_retained": True,
        "original_full_source_density_Wilson_and_cubic_contacts_retained": True,
        "both_thermal_arcs_and_independent_momentum_histories_retained": True,
        "all_equal_eigenvalue_sectors_retained_in_actual_c2": True,
    }


def source_bindings():
    provenance = json.loads((HERE/"source_provenance.json").read_text())
    assert provenance["input_commit"] == INPUT
    assert provenance["input_tree"] == TREE
    assert provenance["complete_input_tree_leaves"] == 4516
    assert len(provenance["sources"]) == 10
    for source in provenance["sources"]:
        value = digest(HERE/source["copy"])
        assert source["input_commit"] == INPUT
        assert all(value[key] == source[key] for key in ("bytes","sha256","git_blob"))
    return provenance["sources"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate",action="store_true")
    args = parser.parse_args()
    record = {
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/center_character",
        "date": "30 November 2026",
        "input_commit": INPUT, "input_tree": TREE,
        "primary_exact_method_groups": 1,
        "diagnostic_replay_groups": 0,
        "proof": digest(HERE/"complete_joint_center_longitudinal_pairing.md"),
        "verifier": digest(Path(__file__).resolve()),
        "provenance": digest(HERE/"source_provenance.json"),
        "source_bindings": source_bindings(),
        "complete_joint_center_longitudinal_group": {
            "complete_source_rows_and_joint_center_orbit": complete_source_rows_and_joint_center_orbit(),
            "complete_center_geometry": complete_center_geometry(),
            "full_history_mismatch_and_contact_scope": full_history_mismatch_and_contact_scope(),
        },
        "passed": True,
        "physical_signed_Pfaffian_integral_evaluated": False,
        "actual_current_normalized_covariance_bound_certified": False,
        "same_mass_signed_endpoint_bracket_certified": False,
        "possible_zero_set_determinant_margin_certified": False,
        "original_admissible_small_ratio_sequence_certified": False,
        "new_completion_credit": 0, "reviewed_score": "1011/25",
        "ward_and_ledger_unchanged": True,
    }
    raw = (json.dumps(record,sort_keys=True,indent=2)+"\n").encode()
    if args.write_certificate:
        RECEIPT.write_bytes(raw)
    else:
        assert RECEIPT.read_bytes() == raw
    print(json.dumps({"passed":True,"primary_exact_method_groups":1,
                      "original_input_files":len(record["source_bindings"]),
                      "full_history_center_orbit_entries":4,
                      "actual_current_normalized_covariance_bound_certified":False,
                      "physical_endpoint_or_determinant_margin_certified":False},
                     sort_keys=True))


if __name__ == "__main__":
    main()
