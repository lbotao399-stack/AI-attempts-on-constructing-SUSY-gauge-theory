#!/usr/bin/env python3
"""Independent omitted-tail arithmetic for the conditional sign obstruction.

This program imports no author interval code. All arithmetic is rational.
It evaluates a conditional vacuum-sign coefficient, not a physical
electric center or the complete remaining gauge integral.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


def logarithm(z, terms=48):
    total = 2 * sum((z ** (2 * k + 1) / (2 * k + 1)
                     for k in range(terms)), Fraction())
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1-z*z))
    return total, total + tail


def omitted_coefficient(order, half_beta, terms=24):
    def finite(value):
        term = value ** (order - 1) / math.factorial(order)
        total = term
        for k in range(1, terms):
            term *= value * value / (k * (order + k))
            total += term
        first_omitted = term * value * value / (terms * (order + terms))
        ratio = value * value / ((terms + 1) * (order + terms + 1))
        assert 0 < ratio < 1
        return total, total + first_omitted / (1-ratio)
    factor = Fraction(order * order, 36 ** 4)
    return factor * finite(half_beta[0])[0], factor * finite(half_beta[1])[1]


def dyadic(exponent):
    return Fraction(2 ** exponent) if exponent >= 0 else Fraction(1, 2 ** (-exponent))


def coarse_interval(interval, exponent, denominator=10**9):
    lower = interval[0] / dyadic(exponent) * denominator
    upper = interval[1] / dyadic(exponent) * denominator
    return {'lower_numerator': lower.numerator // lower.denominator,
            'upper_numerator': -((-upper.numerator) // upper.denominator),
            'denominator': denominator, 'common_factor_power_of_two': exponent}


def evaluate():
    log_two = logarithm(Fraction(1,3))
    log_three_halves = logarithm(Fraction(1,5))
    # beta_36/2 = 2 log36 = 8 log2 + 4 log(3/2).
    half_beta = tuple(8*log_two[i] + 4*log_three_halves[i] for i in (0,1))
    assert half_beta[1] * Fraction(231,230**2) < Fraction(1,30)
    coefficients = [omitted_coefficient(n,half_beta) for n in range(230,236)]
    positive = (sum((a for a,b in coefficients),Fraction()),
                sum((b for a,b in coefficients),Fraction()) + coefficients[-1][1]/29)
    alternating_lower = sum((-b if i%2==0 else a
                             for i,(a,b) in enumerate(coefficients)),Fraction())
    alternating_upper = sum((-a if i%2==0 else b
                             for i,(a,b) in enumerate(coefficients)),Fraction())
    # The omitted alternating tail starts with a negative term.
    alternating = (alternating_lower-coefficients[-1][1]/30, alternating_upper)
    assert alternating[1] < 0
    assert dyadic(-832) < positive[0] < positive[1] < dyadic(-831)
    plus = ((1-positive[1])**6, (1-positive[0])**6)
    minus = ((Fraction(1,36**8)-alternating[1])**6,
             (Fraction(1,36**8)-alternating[0])**6)
    full_minus = Fraction(1,36**48)
    difference = (minus[0]-full_minus*plus[1],
                  minus[1]-full_minus*plus[0])
    assert difference[0] > 0
    defect = (difference[0]**2 / ((1+full_minus**2)*(plus[1]**2+minus[1]**2)),
              difference[1]**2 / ((1+full_minus**2)*(plus[0]**2+minus[0]**2)))
    assert dyadic(-2073) < defect[0] < defect[1] < dyadic(-2072)
    assert minus[1] / plus[0] < dyadic(-241)
    # Therefore r/2 = 1-2z/(1+z)^2 > 1-2^-240.
    vacuum_signs = 36**4//3 - 4*36**3//3 - 2
    assert vacuum_signs == 497662
    assert 2**18 < vacuum_signs < 2**19
    assert vacuum_signs * dyadic(-240) < Fraction(1,2)
    assert vacuum_signs * defect[1] < 1
    lower_exponent = vacuum_signs - 1 + 18 - 2073 - 1
    upper_exponent = vacuum_signs + 19 - 2072
    assert lower_exponent == 495605 and upper_exponent == 495609
    return {
        'passed':True,
        'input_commit':'a00e789ab1062eeca85dc33fa8f1c42cccb71fce',
        'reviewer':'ChatGPT, GPT-6 Astra Pro, /root',
        'algorithm':'positive and alternating omitted character tails; exact Fraction arithmetic',
        'logarithm_terms_per_series':48,
        'positive_bessel_terms_per_order':24,
        'omitted_orders_evaluated':list(range(230,236)),
        'positive_tail':coarse_interval(positive,-832),
        'alternating_tail':coarse_interval(alternating,-832),
        'one_star_overlap_defect':coarse_interval(defect,-2073),
        'overlap_defect_strict_binary_endpoints':[-2073,-2072],
        'vacuum_signs':vacuum_signs,
        'ratio_to_squared_finite_vacuum_mean_strict_binary_endpoints':
            [lower_exponent,upper_exponent],
        'physical_centers_evaluated':0,
        'remaining_gauge_integral_evaluated':False,
        'global_certificate_obstruction_proved':False,
        'additional_primary_groups':0,
        'new_completion_credit':0,
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt',action='store_true')
    args=parser.parse_args()
    result=evaluate()
    result['program_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    path=HERE/'vacuum_schur_independent_receipt.json'
    if args.write_receipt:
        path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        assert result==json.loads(path.read_text())
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
