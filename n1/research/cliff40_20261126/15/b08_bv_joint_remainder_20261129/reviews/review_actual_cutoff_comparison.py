#!/usr/bin/env python3
"""Independent positive-series review of the fixed-cutoff comparison.

Different term counts and direct factorial sums from the author verifier.
No complement subtraction, floating point, or physical source evaluation.
This is review evidence, not an additional primary scientific group.
"""

from fractions import Fraction
import argparse
import hashlib
import json
import math
from pathlib import Path


HERE=Path(__file__).resolve().parent
PACKET=HERE.parent
BINDINGS={
    'actual_cutoff_comparison.md':'94cfe08bb8613341dc43ef886dda23cf1fbcebe7268dad6a2cde956134cea682',
    'verify_actual_cutoff_comparison.py':'ff31b6ea89e454df71d9db4a5dbced8157afc934410852cfc9bce141a6b69ce0',
    'actual_cutoff_comparison_receipt.json':'a14176e9e8124731b29cc1a74778c5a7caef450e7d77eb318bf653da5fd18417',
    'staple/complete_joint_staple_tensor.json':'eb56ff8efb4a0c577a08e4fd14dd7093bc655d0b4b0693b7f6ff647c6250b8b3',
}


def log_interval(z):
    count=48
    lower=2*sum((z**(2*k+1)/(2*k+1) for k in range(count)),Fraction())
    upper=lower+2*z**(2*count+1)/((2*count+1)*(1-z*z))
    return lower,upper


def omitted_coefficient(order,beta):
    count=24
    lower=sum((beta**(2*k+order-1)/
               (2**(2*k+order)*math.factorial(k)*math.factorial(k+order))
               for k in range(count)),Fraction())
    first=beta**(2*count+order-1)/(
        2**(2*count+order)*math.factorial(count)*math.factorial(count+order))
    ratio=beta**2/(4*(count+1)*(count+order+1))
    assert 0<ratio<1
    scale=Fraction(2*order*order,36**4)
    return scale*lower,scale*(lower+first/(1-ratio))


def enclosing_integers(lower,upper):
    scale=10**18
    low=(lower*scale).numerator//(lower*scale).denominator
    value=upper*scale
    high=-((-value.numerator)//value.denominator)
    assert Fraction(low,scale)<lower<upper<Fraction(high,scale)
    return {'lower_integer':low,'upper_integer':high,'denominator':scale}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt',action='store_true')
    args=parser.parse_args()
    for relative,expected in BINDINGS.items():
        assert hashlib.sha256((PACKET/relative).read_bytes()).hexdigest()==expected
    log2=log_interval(Fraction(1,3))
    log_three_halves=log_interval(Fraction(1,5))
    beta=(16*log2[0]+8*log_three_halves[0],16*log2[1]+8*log_three_halves[1])
    assert 14<beta[0]<beta[1]<15
    first_lower=omitted_coefficient(230,beta[0])[0]
    first_upper=omitted_coefficient(230,beta[1])[1]
    assert first_lower>Fraction(1083269,10**6*2**832)
    assert first_upper*Fraction(30,29)<Fraction(1120624,10**6*2**832)
    # Directly sum six omitted representation coefficients, then bound
    # all remaining positive orders by their first term and ratio1/30.
    lower=sum((omitted_coefficient(n,beta[0])[0] for n in range(230,236)),Fraction())
    upper=sum((omitted_coefficient(n,beta[1])[1] for n in range(230,236)),Fraction())
    upper+=omitted_coefficient(236,beta[1])[1]*Fraction(30,29)
    assert Fraction(1,2**832)<lower<upper<Fraction(1,2**831)
    assert Fraction(15*231,2*230**2)<Fraction(1,30)

    # Actual-volume factors, with the original plaquette minimum36^-8.
    one=6*36**12*upper
    two=12*36**12*upper
    assert one/(1-one)<Fraction(1,2**764)
    assert two/(1-two)<Fraction(1,2**763)
    assert 2*764==1528 and 2*763==1526
    assert sum(n*n for n in range(1,15))==1015<2**10

    tensor=json.loads((PACKET/'staple/complete_joint_staple_tensor.json').read_text())
    scale=1<<tensor['dyadic_denominator_power']
    slot=next(row for row in tensor['zero_staple_complete_source_tensor']['single_star_radial_slots'] if row['slot']==[0,0])
    full=tuple(int(x,16) for x in slot['full'])
    error=tuple(int(x,16) for x in slot['error'])
    assert full==(scale,scale)
    assert Fraction(1,2**1597)<Fraction(error[0],scale)
    assert Fraction(error[1],scale)<Fraction(1,2**1596)
    assert 1015*Fraction(error[1],scale)<Fraction(1,2**1586)

    result={
        'reviewer':'ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit',
        'review_type':'independent exact arithmetic and analytic scope review',
        'bindings':BINDINGS,
        'logarithm_terms_each':48,
        'bessel_terms_each':24,
        'positive_omitted_orders_directly_summed':list(range(230,236)),
        'whole_remaining_positive_order_tail':'first omitted order236 times30/29',
        'q_36_228_times_2pow832_enclosure':enclosing_integers(lower*2**832,upper*2**832),
        'full_domain_one_history_source_square_factor':'<2^-1528',
        'full_domain_two_history_source_Gram_factor':'<2^-1526',
        'zero_staple_complete_source_square_factor':'<2^-1586 for a nonzero source',
        'exact_original_source_normalization_preserved':True,
        'original_physical_integrals_evaluated':0,
        'positive_relative_current_margin_proved':False,
        'new_primary_scientific_groups':0,
        'new_completion_credit':0,
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'passed':True,
    }
    destination=HERE/'actual_cutoff_independent_review_receipt.json'
    if args.write_receipt:
        destination.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        assert json.loads(destination.read_text())==result
    print(json.dumps({'passed':True,'independent_review_only':True,'q_scaled_interval':result['q_36_228_times_2pow832_enclosure'],'physical_integrals_evaluated':0},sort_keys=True))


if __name__=='__main__':
    main()
