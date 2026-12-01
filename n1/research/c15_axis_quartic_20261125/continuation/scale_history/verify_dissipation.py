#!/usr/bin/env python3
"""Exact full-cochain controls for the one-step dissipation theorem.

Constructs every original 81-path linear mean, the complete coarse curl,
all translated nine-plaquette fillings, and the selected three-plaquette
strips on two finite quotient geometries. Coefficients are integers with
the common denominator 81. No Hessian sector is selected.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import hashlib
import json


def add_scaled(target, source, coefficient=1):
    for key,value in source.items():
        target[key] += coefficient*value
        if target[key] == 0:
            del target[key]
    return target


def sites(periods):
    return tuple(product(*(range(n) for n in periods)))


def shift(position, direction, amount, periods):
    answer=list(position)
    answer[direction]=(answer[direction]+amount)%periods[direction]
    return tuple(answer)


def path_counter(root, offset, direction, periods):
    word=[(mu,1) for mu in range(4) for _ in range(offset[mu])]
    word += [(direction,1)]*3
    word += [(mu,-1) for mu in reversed(range(4)) for _ in range(offset[mu])]
    position=root
    result=Counter()
    for mu,sign in word:
        if sign<0:
            position=shift(position,mu,-1,periods)
        add_scaled(result,{(position,mu):sign})
        if sign>0:
            position=shift(position,mu,1,periods)
    assert position==shift(root,direction,3,periods)
    return result


def plaquette_counter(position, first, second, periods):
    answer=Counter()
    add_scaled(answer,{(position,first):1})
    add_scaled(answer,{(shift(position,first,1,periods),second):1})
    add_scaled(answer,{(shift(position,second,1,periods),first):-1})
    add_scaled(answer,{(position,second):-1})
    return answer


def verify(periods):
    fine_periods=tuple(3*n for n in periods)
    offsets=sites((3,3,3,3))
    coarse_sites=sites(periods)
    orientations=tuple(combinations(range(4),2))
    all_paths={}
    means_times81={}
    path_count=0
    for X in coarse_sites:
        root=tuple(3*x for x in X)
        for mu in range(4):
            accumulated=Counter()
            for offset in offsets:
                path=path_counter(root,offset,mu,fine_periods)
                all_paths[(X,mu,offset)]=path
                add_scaled(accumulated,path)
                path_count+=1
            means_times81[(X,mu)]=accumulated

    column_occurrences=Counter()
    root_edge_charges=Counter()
    row_count=0
    filled_tiles=0
    nonzero_matrix_rows=0
    for X in coarse_sites:
        root=tuple(3*x for x in X)
        for mu,nu in orientations:
            coarse_curl=Counter()
            add_scaled(coarse_curl,means_times81[(X,mu)])
            add_scaled(coarse_curl,means_times81[(shift(X,mu,1,periods),nu)])
            add_scaled(coarse_curl,means_times81[(shift(X,nu,1,periods),mu)],-1)
            add_scaled(coarse_curl,means_times81[(X,nu)],-1)
            filling=Counter()
            row_occurrences=Counter()
            for offset in offsets:
                for s in range(3):
                    for t in range(3):
                        pos=tuple((root[k]+offset[k]+s*(k==mu)+t*(k==nu))
                                  %fine_periods[k] for k in range(4))
                        add_scaled(filling,plaquette_counter(pos,mu,nu,fine_periods))
                        row_occurrences[(pos,mu,nu)]+=1
                        filled_tiles+=1
            assert coarse_curl==filling
            assert sum(row_occurrences.values())==729  # row sum 729/81 = 9
            column_occurrences.update(row_occurrences)
            nonzero_matrix_rows+=bool(coarse_curl)
            # The offset e_nu minus zero is the negative three-tile strip.
            unit_offset=tuple(1 if k==nu else 0 for k in range(4))
            difference=Counter(all_paths[(X,mu,unit_offset)])
            add_scaled(difference,all_paths[(X,mu,(0,0,0,0))],-1)
            strip=Counter()
            for s in range(3):
                pos=shift(root,mu,s,fine_periods)
                add_scaled(strip,plaquette_counter(pos,mu,nu,fine_periods))
                # A specified cover occurrence has weight 1/81; quotient
                # coincidences may add further occurrences, never remove it.
                assert row_occurrences[(pos,mu,nu)]>=1
            add_scaled(difference,strip)
            assert not difference
            root_edge_charges[(X,mu)]+=1
            row_count+=1

    assert len(column_occurrences)==6*len(sites(fine_periods))
    assert set(column_occurrences.values())=={9}  # column sum 9/81 = 1/9
    assert max(root_edge_charges.values())==3
    return {
        "coarse_periods":list(periods),
        "fine_periods":list(fine_periods),
        "complete_path_words":path_count,
        "coarse_plaquette_rows":row_count,
        "nonzero_complete_curl_rows":nonzero_matrix_rows,
        "fine_plaquette_columns":len(column_occurrences),
        "filled_tile_occurrences":filled_tiles,
        "flux_average_row_sum":"9",
        "flux_average_column_sum":"1/9",
        "selected_strip_tiles":3*row_count,
        "strip_word_equalities":"all exact on full fine-edge coefficient vectors",
        "maximum_charges_per_outgoing_edge":3,
    }


checks=[verify((1,2,1,1)),verify((2,2,2,2))]
assert F(9)*F(1,81)==F(1,9)
assert 3*9==27
assert 9*2*27==486
assert 2*81==162
assert 18*162==2916
assert 3*2916==8748
alpha=F(486,487)
variance=F(8748,487)
young=F(1,972)
assert (1+young)*alpha==F(973,974)
assert (1+young)*variance==F(8757,487)
assert (1+1/young)*24==23352
assert 974*F(8757,487)==17514
assert 974*23352==22744848
assert 3408*17514==59687712
assert 3408*22744849==77514445392
data=Path(__file__).read_bytes()
report={
    "status":"PASS",
    "scope":"Exact complete linear cochain incidences and rational proof constants; no nonlinear or spectral numerical inference.",
    "operator_scope":"Every fine-edge coefficient of every tested curl and strip identity is retained; no Fourier or color-sector truncation.",
    "quotient_checks":checks,
    "coarse_curvature_contraction":"487*||d B A||^2 <= 486*||d A||^2 + 8748*sum Var",
    "history_recurrence_coefficients":["973/974","8757/487","23352"],
    "summed_history_coefficients":["974","17514","22744848"],
    "full_forest_form_coefficients":["974","17514","22744849"],
    "depth_uniform_inverse_bound":"3408*max(22744849,17514/kappa)",
    "equivalent_gap":"min(1/77514445392,kappa/59687712)",
    "script_git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
}
target=Path(__file__).with_name("dissipation_certificate.json")
target.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({
    "status":"PASS",
    "path_words":sum(x["complete_path_words"] for x in checks),
    "coarse_curl_rows":sum(x["coarse_plaquette_rows"] for x in checks),
    "selected_strips":sum(x["coarse_plaquette_rows"] for x in checks),
    "filled_tile_occurrences":sum(x["filled_tile_occurrences"] for x in checks),
    "certificate":str(target),
},indent=2))

