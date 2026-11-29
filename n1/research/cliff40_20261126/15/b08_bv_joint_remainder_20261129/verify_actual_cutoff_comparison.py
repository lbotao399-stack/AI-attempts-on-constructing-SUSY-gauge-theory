#!/usr/bin/env python3
"""Independent positive-tail arithmetic at the unchanged original cutoff.

One exact arithmetic group, with analytic full-source consequences in
actual_cutoff_comparison.md. No physical source or gauge integral is run.
Author: ChatGPT, GPT-6 Astra Pro, /root; human operator Li Botao.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
import json
from math import factorial
from pathlib import Path

HERE=Path(__file__).resolve().parent

def logarithm_bounds(denominator):
    terms=64
    lower=sum((Fraction(2,(2*k+1)*denominator**(2*k+1))
               for k in range(terms)),Fraction())
    upper=lower+Fraction(2*denominator**2,
                        (2*terms+1)*denominator**(2*terms+1)*(denominator**2-1))
    return lower,upper

def first_bessel_over_argument_bounds(argument):
    term=argument**229/Fraction(2**230*factorial(230))
    total=term
    for k in range(1,33):
        term*=argument**2/Fraction(4*k*(230+k))
        total+=term
    next_term=term*argument**2/Fraction(4*33*263)
    next_ratio=argument**2/Fraction(4*34*264)
    assert 0<next_ratio<1
    return total,total+next_term/(1-next_ratio)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt',action='store_true')
    args=parser.parse_args()
    log2=logarithm_bounds(3)
    log_three_halves=logarithm_bounds(5)
    beta=(16*log2[0]+8*log_three_halves[0],16*log2[1]+8*log_three_halves[1])
    assert 14<beta[0]<beta[1]<15
    assert 229<16*beta[0]<16*beta[1]<230
    first_lower=first_bessel_over_argument_bounds(beta[0])[0]*Fraction(2*230**2,36**4)
    upper=first_bessel_over_argument_bounds(beta[1])[1]*Fraction(2*230**2,36**4)*Fraction(30,29)
    assert Fraction(15*231,2*230**2)<Fraction(1,30)
    assert first_lower>Fraction(1083269,10**6*2**832)>Fraction(1,2**832)
    assert upper<Fraction(1120624,10**6*2**832)<Fraction(1,2**831)
    assert 36**8<2**42
    assert 6*36**4==10077696<2**24
    assert 12*36**4<2**25
    assert Fraction(1,2**765)/(1-Fraction(1,2**765))<Fraction(1,2**764)
    assert Fraction(1,2**764)/(1-Fraction(1,2**764))<Fraction(1,2**763)
    assert sum(n*n for n in range(1,15))==1015<2**10
    assert 1596-10==1586
    tensor_path=HERE/'staple/complete_joint_staple_tensor.json'
    tensor=json.loads(tensor_path.read_text())
    scale=1<<tensor['dyadic_denominator_power']
    rows=tensor['zero_staple_complete_source_tensor']['single_star_radial_slots']
    zero=next(x for x in rows if x['slot']==[0,0])
    full=tuple(int(x,16) for x in zero['full'])
    error=tuple(int(x,16) for x in zero['error'])
    assert full==(scale,scale)
    assert (error[0]<<1597)>full[1]
    assert (error[1]<<1596)<full[0]
    result={
        'author':'ChatGPT, GPT-6 Astra Pro, /root',
        'human_operator':'Li Botao',
        'input_commit':'24f76c47a2763848e40f95aaaa58f7ffc485c0eb',
        'status':'passed','scientific_method_groups_passed':1,
        'method':'positive omitted-character series; no subtraction from one',
        'period':36,'beta':'4 log36','cutoff':228,
        'logarithm_terms_each':64,'bessel_positive_terms':33,
        'first_omitted_term_lower_scaled_by_2pow832':'1083269/1000000',
        'whole_tail_upper_scaled_by_2pow832':'1120624/1000000',
        'whole_tail_strict_binary_bounds':['2^-832','2^-831'],
        'one_history_relative_weight_bound':'<2^-764',
        'one_history_squared_source_weighted_bound':'<=2^-1528',
        'two_history_relative_weight_bound':'<2^-763',
        'two_history_source_weighted_gram_bound':'<=2^-1526',
        'complete_source_point_evaluation_constant':1015,
        'zero_staple_complete_source_squared_bound':'<=2^-1586',
        'strict_source_bounds_require_nonzero_source':True,
        'physical_current_or_signed_center_evaluated':False,
        'current_normalization_comparison_proved':False,
        'new_completion_credit':0,
        'bindings':[{'path':p,'sha256':hashlib.sha256((HERE/p).read_bytes()).hexdigest()}
                    for p in ('actual_cutoff_comparison.md','verify_actual_cutoff_comparison.py',
                              'staple/complete_joint_staple_tensor.json')]
    }
    target=HERE/'actual_cutoff_comparison_receipt.json'
    if args.write_receipt:
        target.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        assert json.loads(target.read_text())==result
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__':
    main()
