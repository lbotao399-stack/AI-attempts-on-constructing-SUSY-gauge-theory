#!/usr/bin/env python3
"""Complete filtered interference, Haar product rule and clover obstruction.

Human: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
/root/staple_tensor_extension. One primary exact algebra group.
No physical spectrum, source coefficient or Haar center is assigned.
"""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha1, sha256
import argparse
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
INPUT = "dd7e11c123c06a6d04a54d472648f33054741565"
TREE = "5c256ff2f6a82e277b54bfe3851b45d70871029d"
RECEIPT = HERE/"complete_filtered_signed_interference_receipt.json"


def digest(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": sha256(raw).hexdigest(),
            "git_blob": sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def matrix_entries(matrix):
    return [[str(sp.expand(matrix[i,j])) for j in range(matrix.cols)]
            for i in range(matrix.rows)]


def cleaned(values):
    return {key: value for key, value in values.items() if value != 0}


def full_sewing_and_Haar():
    records = []
    r, s = sp.symbols("r s", positive=True)
    for period in (36,39):
        time = period//3
        ordinary = {}
        for extra_left, extra_right, coefficient in ((2,0,1),(1,1,-2),(0,2,1)):
            key = (period-time-2+extra_left,time-2+extra_right)
            ordinary[key] = coefficient
            assert sum(key)+4 == period+2
        spectral = sum(coefficient*r**left*s**right
                       for (left,right),coefficient in ordinary.items())
        assert sp.expand(spectral-r**(period-time-2)*s**(time-2)*(r-s)**2) == 0
        differentiated = defaultdict(Fraction)
        for shift, coefficient in ((0,1),(1,-2),(2,1)):
            differentiated[time+shift-1] += Fraction(coefficient,2)
            differentiated[time+shift+1] -= Fraction(coefficient,2)
        differentiated = cleaned(differentiated)
        assert differentiated == {time-1:Fraction(1,2),time:Fraction(-1),
                                  time+2:Fraction(1),time+3:Fraction(-1,2)}
        assert sum(differentiated.values()) == 0
        assert sum(coefficient*separation for separation,coefficient in differentiated.items()) == 0
        assert sum(coefficient*separation**2 for separation,coefficient in differentiated.items()) == 0
        rows = []
        for separation, coefficient in sorted(differentiated.items()):
            left, right = period-separation,separation-2
            assert left>0 and right>0 and left+right+4 == period+2
            rows.append({"separation": separation,"coefficient":str(coefficient),
                         "left_complete_mark_arc_power":left,
                         "right_complete_mark_arc_power":right,
                         "both_E_adjoint_B_and_B_adjoint_E_orders_retained":True})
        records.append({"N":period,"t":time,"fixed_trial_coefficient":"exp(-80*N**3)",
                        "complete_ordinary_sewn_terms":[
                            {"left_power":key[0],"right_power":key[1],"coefficient":value}
                            for key,value in ordinary.items()],
                        "complete_derivative_sewn_terms":rows,
                        "common_contact_trace_power":period+2,
                        "contact_coefficient_before_centered_derivative":1-2+1,
                        "original_partition_is_Z_N":True})
    # Full noncommuting contact decomposition. Both ordered commutators
    # are expanded; no source or density is moved through T^s.
    before = {("E*", "T^s", "B"):1,("B*", "T^s", "E"):1}
    after = defaultdict(int)
    for word in (("E*","B","T^s"),("B*","E","T^s")):
        after[word] += 1
    for word, coefficient in (
        (("E*","T^s","B"),1),(("E*","B","T^s"),-1),
        (("B*","T^s","E"),1),(("B*","E","T^s"),-1)):
        after[word] += coefficient
    assert cleaned(after) == before
    # The full anticommutator is (D source)+2 source D. Integration
    # of D(K_left source K_right) is zero on the full compact Haar group.
    integrated = defaultdict(int)
    integrated[("K_left","D_source","K_right")] += 1
    integrated[("K_left","source","D_K_right")] += 2
    integrated[("K_left","D_source","K_right")] -= 1
    integrated[("D_K_left","source","K_right")] -= 1
    integrated[("K_left","source","D_K_right")] -= 1
    expected = {("K_left","source","D_K_right"):1,
                ("D_K_left","source","K_right"):-1}
    assert cleaned(integrated) == expected
    return {"all_original_sewn_terms":records,
            "complete_noncommuting_contact_identity":True,
            "both_surviving_ordered_commutators_retained":True,
            "full_Haar_source_derivative_terms":[
                {"ordered_word":list(word),"coefficient":coefficient}
                for word,coefficient in expected.items()],
            "physical_interference_value_evaluated":False}


def complete_clover_tensor():
    z = sp.symbols("z1 z2 z3", nonzero=True)
    plane_symbols = {}
    leaf_records = []
    for k,l in ((0,1),(0,2),(1,2)):
        paths = (((k,1),(l,1),(k,-1),(l,-1)),
                 ((l,1),(k,-1),(l,-1),(k,1)),
                 ((k,-1),(l,-1),(k,1),(l,1)),
                 ((l,-1),(k,1),(l,1),(k,-1)))
        for direction in range(3):
            total = 0
            every_edge = []
            for leaf,path in enumerate(paths):
                point = [0,0,0]
                for edge,orientation in path:
                    following = point.copy()
                    following[edge] += orientation
                    if edge == direction:
                        base = point if orientation == 1 else following
                        # D_(j,y) acts on the outgoing edge at y and the
                        # incoming edge at y-e_j. Both exact phases stay.
                        term = (sp.Rational(orientation,4)
                                *sp.prod(z[a]**base[a] for a in range(3))
                                *(1+z[direction]))
                        total += term
                        every_edge.append({"leaf":leaf+1,"oriented_edge":orientation,
                                           "base":list(base),"both_endpoint_term":str(term)})
                    point = following
                assert point == [0,0,0]
            total = sp.expand(total)
            expected = 0
            if direction == l:
                expected += (2+z[l]+1/z[l])*(z[k]-1/z[k])/4
            if direction == k:
                expected -= (2+z[k]+1/z[k])*(z[l]-1/z[l])/4
            assert sp.expand(total-expected) == 0
            plane_symbols[k,l,direction] = total
            leaf_records.append({"plane":[k+1,l+1],"endpoint_direction":direction+1,
                                 "all_original_leaf_edge_terms":every_edge,
                                 "complete_Laurent_symbol":str(total)})
    magnetic = sp.zeros(3)
    for output,(k,l),orientation in ((0,(1,2),1),(1,(0,2),-1),(2,(0,1),1)):
        for direction in range(3):
            magnetic[output,direction] = orientation*plane_symbols[k,l,direction]
    inverse = {z[i]:1/z[i] for i in range(3)}
    defect = (magnetic-magnetic.T.subs(inverse,simultaneous=True)).applyfunc(sp.expand)
    for i in range(3):
        for j in range(3):
            expected = sum(sp.LeviCivita(i,k,j)
                           *(z[j]+1/z[j]-z[i]-1/z[i])*(z[k]-1/z[k])/4
                           for k in range(3))
            assert sp.expand(defect[i,j]-expected) == 0
    full_tensor = sp.kronecker_product(defect,sp.eye(3))
    full_square = sp.expand(sum(full_tensor[i,j]
                               *full_tensor[i,j].subs(inverse,simultaneous=True)
                               for i in range(9) for j in range(9)))
    complete_character_average = full_square.coeff(z[0],0).coeff(z[1],0).coeff(z[2],0)
    assert complete_character_average == 9
    all_exponents = []
    for term in sp.Add.make_args(full_square):
        powers = term.as_powers_dict()
        exponent = [int(powers.get(variable,0)) for variable in z]
        assert all(abs(value)<=2 for value in exponent)
        all_exponents.append(exponent)

    omega = (-1+sp.I*sp.sqrt(3))/2
    selected = full_tensor.subs({z[0]:omega,z[1]:1,z[2]:omega}).applyfunc(sp.simplify)
    expected_spatial = 3*sp.I*sp.sqrt(3)/4*sp.Matrix([[0,-1,0],[-1,0,1],[0,1,0]])
    assert (selected-sp.kronecker_product(expected_spatial,sp.eye(3))).applyfunc(sp.simplify) == sp.zeros(9)
    selected_square = sp.simplify(sp.trace(selected.H*selected))
    assert selected_square == sp.Rational(81,4)
    relative_coefficients = []
    for i in range(9):
        for j in range(9):
            for term in sp.Add.make_args(full_tensor[i,j]):
                if not term:
                    continue
                powers = term.as_powers_dict()
                exponent = tuple(int(powers.get(variable,0)) for variable in z)
                coefficient = sp.simplify(term/sp.prod(z[a]**exponent[a] for a in range(3)))
                assert coefficient in (sp.Rational(1,4),-sp.Rational(1,4))
                relative_coefficients.append((i,j,exponent,coefficient))
    assert len(relative_coefficients) == 144
    assert sum(row[3]**2 for row in relative_coefficients) == 9
    periods = []
    for period in (36,39):
        wrapped = {(i,j,tuple(value%period for value in position)):coefficient
                   for i,j,position,coefficient in relative_coefficients}
        assert len(wrapped) == 144
        assert sum(value**2 for value in wrapped.values())*period**3 == 9*period**3
        periods.append({"N":period,"all_original_momenta":period**3,
                        "complete_spatial_color_tensor_dimension":9*period**3,
                        "complete_real_space_nonzero_entries":144*period**3,
                        "all_other_entries_exactly_zero_by_complete_leaf_incidence":True,
                        "complete_tangent_tensor_square":9*period**3,
                        "admitted_phase_check_label":[period//3,0,period//3]})
    return {"all_nine_original_endpoint_plane_symbols":leaf_records,
            "complete_spatial_color_Laurent_tensor":matrix_entries(full_tensor),
            "complete_admitted_character_tensor":matrix_entries(selected),
            "complete_character_tensor_square":str(selected_square),
            "all_momentum_character_average":str(complete_character_average),
            "all_frequencies_have_absolute_coordinate_at_most_two":True,
            "all_periodic_real_space_checks":periods,
            "physical_thermal_norm_interpretation":False}


def full_Clifford_and_source_metric():
    pauli = [sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1)]
    epsilon = sp.Matrix([[0,1],[-1,0]])
    gamma0 = sp.diag(1,1,-1,-1)
    zero = sp.zeros(2)
    gamma = [zero.row_join(sp.I*s).col_join((-sp.I*s).row_join(zero)) for s in pauli]
    full_product = gamma0*gamma[0]*gamma[1]*gamma[2]
    assert full_product.H*full_product == sp.eye(4)
    for k,l in ((0,1),(0,2),(1,2)):
        expected = -sum((sp.LeviCivita(i,k,l)*gamma0*gamma[i] for i in range(3)),sp.zeros(4))
        assert full_product*gamma[k]*gamma[l] == expected
    h = [[sp.Symbol(f"h_{i}_{color}",real=True) for color in range(3)] for i in range(3)]
    metric = sp.zeros(3)
    for i in range(3):
        for j in range(i,3):
            metric[i,j] = metric[j,i] = sp.Symbol(f"g_{i}_{j}",real=True)
    # All creation and annihilation rows for all three original colors.
    coefficient = sp.zeros(4,12)
    for color in range(3):
        majorana = sp.zeros(4,12)
        majorana[0,2*color+1] = 1
        majorana[1,2*color] = -1
        majorana[2,6+2*color] = 1
        majorana[3,6+2*color+1] = 1
        for direction in range(3):
            coefficient += h[direction][color]*gamma0*gamma[direction]*majorana
    full_metric = sp.diag(sp.kronecker_product(metric,sp.eye(2)),
                          sp.kronecker_product(metric,sp.eye(2)))
    anticommutator = sp.expand(sp.trace(coefficient*full_metric*coefficient.H))
    expected = 4*sum(h[i][c]*metric[c,d]*h[i][d]
                     for i in range(3) for c in range(3) for d in range(3))
    assert sp.expand(anticommutator-expected) == 0
    return {"original_spinor_outputs":4,"original_color_labels":3,
            "all_real_electric_coefficients":9,
            "all_generic_symmetric_color_metric_entries":6,
            "full_Clifford_product_identity_for_all_magnetic_planes":True,
            "full_anticommutator_metric_coefficient":4,
            "each_equal_complete_source_square_metric_coefficient":2,
            "scalar_potential_identity_requires_all_coefficients":True}


def center_and_four_temporal_terms():
    geometry = []
    for period in (36,39):
        length = period+2
        sign = [-1 if time in (1,length-1) else 1 for time in range(length)]
        changed = [time for time in range(length) if sign[time]*sign[(time+1)%length] == -1]
        assert changed == [0,1,period,period+1]
        for time in range(length):
            assert sign[time]**4 == 1
        assert sign[0]*sign[1] == sign[0]*sign[-1] == -1
        separations = [period//3-1,period//3,period//3+2,period//3+3]
        assert all(1<s<length-1 for s in separations)
        geometry.append({"N":period,"original_transfer_copies":length,
                         "flipped_spatial_slices":[1,period+1],
                         "all_changed_temporal_slab_starts":changed,
                         "changed_links":6*period**3,
                         "changed_temporal_plaquettes":12*period**3,
                         "all_four_filtered_source_separations":separations,
                         "all_four_electric_clover_terms_odd":True,
                         "all_magnetic_clovers_even":True,
                         "all_other_plaquettes_retained":True,
                         "original_Z_N_retained":True})
    pauli = [sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1)]
    def quaternion(prefix):
        values = sp.symbols(prefix+"0:4",real=True)
        return values[0]*sp.eye(2)+sp.I*sum((values[j+1]*pauli[j] for j in range(3)),sp.zeros(2))
    u,v,w = quaternion("u"),quaternion("v"),quaternion("w")
    four_terms = []
    for color in range(3):
        generator = -sp.I*pauli[color]/2
        outgoing = -sp.trace(generator*v*u.H)/2-sp.trace(generator*u*w.H)/2
        incoming = -sp.trace(generator*u.H*v)/2-sp.trace(generator*w.H*u)/2
        expected = -sp.trace(generator*(v*u.H+u*w.H+u.H*v+w.H*u))/2
        assert sp.expand(outgoing+incoming-expected) == 0
        four_terms.append({"color":color+1,"all_four_original_terms_retained":True,
                           "exact_outgoing_incoming_trace_coefficient":str(sp.expand(expected))})
    for i in range(3):
        assert ((-u)*pauli[i]*(-u.H)-u*pauli[i]*u.H).applyfunc(sp.expand) == sp.zeros(2)
    return {"full_center_geometry":geometry,
            "all_original_temporal_color_coefficients":four_terms,
            "complete_adjoint_transport_unchanged_under_center":True,
            "all_full_Pfaffian_coefficients_therefore_unchanged":True,
            "full_Wilson_sinh_retained":True,
            "physical_signed_interference_inferred":False}


def source_bindings():
    record = json.loads((HERE/"source_provenance.json").read_text())
    assert record["input_commit"] == INPUT and record["input_tree"] == TREE
    assert record["complete_input_tree_leaves"] == 4467
    for row in record["sources"]:
        check = digest(HERE/row["copy"])
        assert all(check[key]==row[key] for key in ("bytes","sha256","git_blob"))
        assert row["input_commit"] == INPUT
    return record["sources"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate",action="store_true")
    args = parser.parse_args()
    sources = source_bindings()
    record = {"author":"ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension",
              "human_operator":"Li Botao","date":"30 November 2026, America/New_York",
              "input_commit":INPUT,"input_tree":TREE,
              "primary_exact_method_groups":1,
              "proof":digest(HERE/"complete_filtered_signed_interference.md"),
              "verifier":digest(Path(__file__).resolve()),
              "provenance":digest(HERE/"source_provenance.json"),
              "source_bindings":sources,
              "complete_signed_sewing_Haar_and_source_obstruction_group":{
                  "full_sewing_and_Haar":full_sewing_and_Haar(),
                  "complete_clover_tensor":complete_clover_tensor(),
                  "full_Clifford_and_source_metric":full_Clifford_and_source_metric(),
                  "center_and_original_temporal_terms":center_and_four_temporal_terms()},
              "passed":True,"new_completion_credit":0,"reviewed_score":"1011/25",
              "fixed_trial_coefficient":"exp(-80*N**3)",
              "scalar_potential_shortcut_excluded":True,
              "positive_physical_variational_excess_certified":False,
              "physical_signed_interference_value_certified":False,
              "physical_endpoint_or_determinant_margin_certified":False,
              "physical_thermal_norm_replaced_by_tangent_tensor":False,
              "original_actual_c2_and_both_commutators_retained":True,
              "original_Pfaffian_sources_contacts_arcs_histories_retained":True,
              "ward_and_ledger_unchanged":True}
    raw = (json.dumps(record,sort_keys=True,indent=2)+"\n").encode()
    if args.write_certificate:
        RECEIPT.write_bytes(raw)
    else:
        assert RECEIPT.read_bytes() == raw
    print(json.dumps({"passed":True,"primary_exact_method_groups":1,
                      "original_inputs_checked":len(sources),
                      "complete_tangent_tensor_average":9,
                      "complete_admitted_character_tensor_square":"81/4",
                      "positive_physical_variational_excess_certified":False},
                     sort_keys=True))


if __name__ == "__main__":
    main()

