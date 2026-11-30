#!/usr/bin/env python3
"""Distinct exact review of the full polynomial trial; no author imports.

Human: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
/root/staple_tensor_extension. Zero additional primary groups.
The finite matrices below test algebra only and are not physical sources.
"""
from fractions import Fraction
from hashlib import sha1, sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
INPUT = "dd7e11c123c06a6d04a54d472648f33054741565"
TREE = "5c256ff2f6a82e277b54bfe3851b45d70871029d"


def binding(filesystem_path, **location):
    raw = filesystem_path.read_bytes()
    return {**location, "bytes": len(raw), "sha256": sha256(raw).hexdigest(),
            "git_blob": sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def real_trace(matrix):
    entries=matrix.to_list()
    value=sum(entries[i][i].x for i in range(len(entries)))
    return sp.Rational(value.numerator,value.denominator)


def adjoint(matrix):
    return matrix.transpose().applyfunc(lambda value: QQ_I(value.x,-value.y),QQ_I)


def complete_matrix_sewing():
    # Positive non-diagonal transfer and four full adjoint-closed outputs.
    # They are independent finite matrices for an algebraic audit only.
    lower = sp.Matrix([[1,0,0,0],[1,1,0,0],[0,1,2,0],[1,0,1,1]])
    transfer = lower*lower.T+sp.eye(4)
    first = sp.Matrix(4,4,lambda i,j: (i+1)*(j+2)-2*j
                      +sp.I*((i+2*j)%3-1))
    second = sp.Matrix(4,4,lambda i,j: (i-j)**2+2*i-j
                       +sp.I*((2*i+j)%5-2))
    third = sp.Matrix(4,4,lambda i,j: (i+2)*(j+1)-3*i
                      +sp.I*((i+3*j)%4-1))
    fourth = sp.Matrix(4,4,lambda i,j: (i+j+1)**2-2*j
                       +sp.I*((3*i+2*j)%5-2))
    assert transfer != sp.diag(*transfer.diagonal())
    transfer,first,second,third,fourth=[DomainMatrix.from_Matrix(item,fmt="dense").convert_to(QQ_I)
                                      for item in (transfer,first,second,third,fourth)]
    electric = [first,adjoint(first),second,adjoint(second)]
    magnetic = [third,adjoint(third),fourth,adjoint(fourth)]
    assert all(transfer*item != item*transfer for item in electric+magnetic)
    assert all(adjoint(electric[a]) == electric[a^1] for a in range(4))
    assert all(adjoint(magnetic[a]) == magnetic[a^1] for a in range(4))
    powers = [DomainMatrix.eye((4,4),QQ_I).to_dense()]
    for _ in range(53):
        powers.append(powers[-1]*transfer)

    def ad(column):
        return [transfer*item-item*transfer for item in column]

    def columns(column):
        return [column,
                [(transfer*item+item*transfer)/QQ_I(2) for item in column],
                [(powers[2]*item+item*powers[2])/QQ_I(2) for item in column],
                [transfer*item*transfer for item in column]]

    electric_basis, magnetic_basis = columns(electric), columns(magnetic)
    direction = ad(ad(electric))
    magnetic_direction = ad(ad(magnetic))
    for a in range(4):
        assert direction[a] == 2*(electric_basis[2][a]-electric_basis[3][a])

    def ordinary(period,cut,left,right):
        return sum(real_trace(powers[period-cut-2]*adjoint(left[a])
                              *powers[cut-2]*right[a]) for a in range(4))

    def derivative(period,cut,left,right):
        return (ordinary(period,cut-1,left,right)
                -ordinary(period,cut+1,left,right))/2

    def arcs(cut,left,right):
        commutator_left,commutator_right = ad(left),ad(right)
        answer = sp.Integer(0)
        for k in range(cut):
            for before,after in ((2*cut-3-k,cut-3+k),
                                 (2*cut-4-k,cut-2+k)):
                answer += sum(real_trace(adjoint(commutator_left[a])*powers[before]
                                         *commutator_right[a]*powers[after])
                              for a in range(4))/4
        return answer

    def explicit_cut_sum(period,cut,left,right,coefficients,total_shift):
        return sum(coefficient*sum(real_trace(
            powers[period+total_shift-(cut+offset)-2]*adjoint(left[a])
            *powers[cut+offset-2]*right[a]) for a in range(4))
            for offset,coefficient in coefficients)

    results = []
    for period in (42,45):
        cut = period//3
        for i,j in combinations_with_replacement(range(4),2):
            direct = derivative(period,cut,electric_basis[i],magnetic_basis[j])
            assert direct == arcs(cut,electric_basis[i],magnetic_basis[j])
        direct_cross = derivative(period,cut,direction,magnetic)
        direct_square = derivative(period,cut,direction,direction)
        direct_original_cross = derivative(period,cut,electric,magnetic)
        direct_original_square = derivative(period,cut,electric,electric)
        magnetic_square = derivative(period,cut,magnetic,magnetic)
        original_direction_cross = derivative(period,cut,electric,direction)
        assert direct_square>0 and direct_original_square>0 and magnetic_square>0
        assert direct_cross == explicit_cut_sum(period,cut,electric,magnetic,
            [(-1,sp.Rational(1,2)),(0,-1),(2,1),(3,sp.Rational(-1,2))],2)
        assert direct_square == explicit_cut_sum(period,cut,electric,electric,
            [(-1,sp.Rational(1,2)),(0,-2),(1,sp.Rational(5,2)),
             (3,sp.Rational(-5,2)),(4,2),(5,sp.Rational(-1,2))],4)
        assert direct_cross == derivative(period,cut,electric,magnetic_direction)
        for sign in (1,-1):
            complete_trial = [electric[a]+sign*direction[a] for a in range(4)]
            shifted = [electric[a]+magnetic[a]/QQ_I(2) for a in range(4)]
            full_excess = (2*derivative(period,cut,complete_trial,shifted)
                           -derivative(period,cut,complete_trial,complete_trial)
                           -magnetic_square/4)
            assert full_excess == (direct_original_square+direct_original_cross
                                   -magnetic_square/4+sign*direct_cross-direct_square)
            assert derivative(period,cut,complete_trial,complete_trial) == (
                direct_original_square+2*sign*original_direction_cross+direct_square)
        # This audit records exact values as hashes to avoid gigantic unhelpful integers.
        exact_values = json.dumps([str(value) for value in (
            direct_cross,direct_square,direct_original_square,magnetic_square,
            original_direction_cross)],separators=(",",":"))
        results.append({"N":period,"t":cut,"full_matrix_dimension":4,
                        "complete_adjoint_closed_outputs":4,
                        "all_degree_two_cross_pairs_checked":10,
                        "both_thermal_arc_terms_per_pair":2*cut,
                        "both_trial_signs_checked":True,
                        "full_noncommuting_trace_values_sha256":sha256(exact_values.encode()).hexdigest(),
                        "physical_transfer_or_source_values_assigned":False})
    return results


def independent_scalar_maxima():
    x = sp.Symbol("x")
    results = []
    expected = {1:1169935035612154209710183967,
                2:80733985049989808991702775}
    for moment in (1,2):
        full_weight = x**11*(1-x)**(2*moment)*(1-x*x)*(1-x**12)/(1+x**36)
        numerator,denominator = sp.fraction(sp.cancel(sp.diff(full_weight,x)))
        stationary = sp.Poly(sp.cancel(numerator/(
            x**10*(1-x)**(2*moment+1)*(1+x))),x)
        assert stationary.degree() == 48
        assert stationary.count_roots(0,1) == 1
        assert stationary.eval(0)>0 and stationary.eval(1)<0
        intervals = stationary.intervals(eps=sp.Rational(1,10**34),inf=0,sup=1)
        assert len(intervals)==1 and intervals[0][1]==1
        low,high = intervals[0][0]
        assert stationary.eval(low)>0 and stationary.eval(high)<0
        low_value = sp.cancel(full_weight.subs(x,low))
        high_value = (high**11*(1-low)**(2*moment)*(1-low*low)
                      *(1-low**12)/(1+low**36))
        assert sp.Rational(expected[moment],10**30)<low_value
        assert high_value<sp.Rational(expected[moment]+1,10**30)
        results.append({"moment":moment,"t":12,
                        "stationary_polynomial_degree":48,
                        "exact_Sturm_root_count_in_open_unit_interval":1,
                        "stationary_x_interval":[str(low),str(high)],
                        "scalar_maximum_interval":[expected[moment],expected[moment]+1,10**30],
                        "two_orientation_physical_multiplier":"12/(1+m)",
                        "interacting_moment_evaluated":False})
    return results


def all_time_constants_and_variation():
    x = sp.Symbol("x")
    rows = []
    for time in (14,15):
        for moment in (1,2):
            power = 2*moment+1
            exact = x**(time-1)*(1-x)**(2*moment)*(1-x*x)*(1-x**time)
            coarse = 2*x**(time-1)*(1-x)**power*(1+x**(3*time))
            positive = x**(time-1)*(1-x)**power*(1-x+(1+x)*x**time+2*x**(3*time))
            assert sp.expand(coarse-exact-positive)==0
            maximum_point=Fraction(time-1,time+power-1)
            maximum=24*maximum_point**(time-1)*(1-maximum_point)**power
            expected=Fraction(24*power**power*(time-1)**(time-1),
                              (time+power-1)**(time+power-1))
            assert maximum==expected
            rows.append({"t":time,"moment":moment,"complete_coarse_constant":24*power**power,
                         "bound_times_one_plus_m":str(maximum)})
    A,C,BB,EE,EB,FF,u = sp.symbols("A C BB EE EB FF u",real=True)
    excess=sp.expand(2*(A+C/2+u*EE+u*EB/2)-(A+2*u*EE+u*u*FF)-BB/4)
    assert excess==A+C-BB/4+u*EB-u*u*FF
    assert EE not in excess.free_symbols
    return {"coarse_constant_checks":rows,
            "complete_electric_cross_cancelled":True,
            "all_real_trial_coefficients_checked_symbolically":True,
            "explicit_original_direction":"exp(-80*N**3)*[T,[T,T_chiE]]",
            "extra_transfer_powers_do_not_change_original_partition":True,
            "actual_c2_and_complete_source_norm_kept":True,
            "positive_variational_excess_inferred":False}


def independent_results():
    return {"noncommuting_complete_trace_audit":complete_matrix_sewing(),
            "independent_Sturm_moment_maxima":independent_scalar_maxima(),
            "all_time_bounds_and_signed_excess":all_time_constants_and_variation(),
            "additional_primary_groups":0,"additional_diagnostic_groups":0}


def main():
    record=json.loads((HERE/"staple_trial_review.json").read_text())
    assert record["input_commit"]==INPUT and record["input_tree"]==TREE
    assert record["additional_primary_groups"]==record["new_completion_credit"]==0
    for row in record["bindings"]:
        assert binding(PACKET/row["path"],path=row["path"])==row
    assert record["review_document_sha256"]==sha256((HERE/"staple_trial_review.md").read_bytes()).hexdigest()
    assert record["review_verifier_sha256"]==sha256(Path(__file__).read_bytes()).hexdigest()
    provenance=json.loads((PACKET/"trial/source_provenance.json").read_text())
    assert len(provenance["sources"])==7
    for row in provenance["sources"]:
        raw=(PACKET/"trial"/row["copy"]).read_bytes()
        assert len(raw)==row["bytes"] and sha256(raw).hexdigest()==row["sha256"]
        assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==row["git_blob"]
    assert record["independent_exact_results"]==independent_results()
    print(json.dumps({"passed":True,"review_bindings_checked":len(record["bindings"]),
                      "original_source_copies_checked":7,"additional_primary_groups":0,
                      "physical_variational_margin_certified":False},sort_keys=True))


if __name__=="__main__":
    main()
