#!/usr/bin/env python3
"""Exact finite center integration and its complete covariance subtraction.

One method group. No physical source coefficients are assigned. The
actual N=36 interval concerns only the aligned vacuum mean factor.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
INPUT = 'a00e789ab1062eeca85dc33fa8f1c42cccb71fce'
DEPENDENCY = 'contractions/complete_electric_center_contraction_certificate.json'
DEPENDENCY_SHA256 = 'c37edc8cd9272e681c6f4372e0069f4f7b6978b030ce37bb82872549e5cb9a27'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def binary(exponent):
    return Fraction(2**exponent) if exponent >= 0 else Fraction(1, 2**(-exponent))


def coarse_interval(endpoints, exponent):
    denominator = 10**9
    scaled = [value / binary(exponent) * denominator for value in endpoints]
    lower = scaled[0].numerator // scaled[0].denominator
    upper = -((-scaled[1].numerator) // scaled[1].denominator)
    assert Fraction(lower, denominator) * binary(exponent) < endpoints[0]
    assert endpoints[1] < Fraction(upper, denominator) * binary(exponent)
    return {'lower_numerator': lower, 'upper_numerator': upper,
            'denominator': denominator, 'common_factor_power_of_two': exponent}


def algebra():
    # These formal variables are coefficients of the existing full weights
    # and their exact finite sums, not substitutions for physical sources.
    full_mean, finite_mean, full_square, mixed, finite_square = sp.symbols(
        'full_mean finite_mean full_square mixed finite_square', real=True)
    marked_full, marked_finite, marked_full_at_change, marked_finite_at_change = sp.symbols(
        'marked_full marked_finite marked_full_at_change marked_finite_at_change', real=True)
    source_first, source_second = sp.symbols('source_first source_second', real=True)

    parent = (full_square * marked_full**2 - 2 * mixed * marked_full * marked_finite
              + finite_square * marked_finite**2)
    integrated = (full_mean * marked_full - finite_mean * marked_finite)**2
    covariance = ((full_square-full_mean**2) * marked_full**2
                  - 2*(mixed-full_mean*finite_mean)*marked_full*marked_finite
                  + (finite_square-finite_mean**2)*marked_finite**2)
    assert sp.expand(parent-integrated-covariance) == 0
    assert sp.expand(covariance).coeff(marked_full, 1).coeff(marked_finite, 1) == (
        2*full_mean*finite_mean-2*mixed)
    assert [sp.expand(parent).coeff(monomial) for monomial in
            (marked_full**2, marked_full*marked_finite, marked_finite**2)] == [
                full_square, -2*mixed, finite_square]
    assert [sp.expand(integrated).coeff(monomial) for monomial in
            (marked_full**2, marked_full*marked_finite, marked_finite**2)] == [
                full_mean**2, -2*full_mean*finite_mean, finite_mean**2]

    replacements = {marked_full: marked_full-marked_full_at_change,
                    marked_finite: marked_finite-marked_finite_at_change}
    for source_product in (source_first**2, source_first*source_second, source_second**2):
        assert sp.expand(source_product*(parent-integrated-covariance)) == 0
        assert sp.expand(source_product*(parent-integrated-covariance).subs(
            replacements, simultaneous=True)/4) == 0

    at_change = integrated.subs({marked_full: marked_full_at_change,
                                marked_finite: marked_finite_at_change}, simultaneous=True)
    even = (full_mean*(marked_full+marked_full_at_change)
            - finite_mean*(marked_finite+marked_finite_at_change))**2/4
    odd = (full_mean*(marked_full-marked_full_at_change)
           - finite_mean*(marked_finite-marked_finite_at_change))**2/4
    assert sp.expand((integrated+at_change)/2-even-odd) == 0
    # Every entry retains the complete source product and both full weights.
    return {'complete_source_products': 3, 'complete_weight_families': 9,
            'mixed_weight_coefficient': -2,
            'unpaired_covariance_identity': True,
            'paired_covariance_identity': True,
            'complete_even_odd_identity': True,
            'source_coefficients_numerically_assigned': 0}


def interval():
    path = PACKET / DEPENDENCY
    assert digest(path) == DEPENDENCY_SHA256
    receipt = json.loads(path.read_text())
    assert receipt['input_commit'] == INPUT and receipt['passed'] is True
    supplied = receipt['conditional_character_certificate']
    assert supplied['period'] == 36 and supplied['cutoff'] == 228
    assert supplied['retained_character_labels'] == list(range(229))
    assert supplied['precision_bits'] == 4096
    scale = 2**supplied['precision_bits']
    endpoints = supplied['finite_endpoint_values_dyadic']
    plus = tuple(Fraction(int(value,16), scale) for value in endpoints['k_J_plus_one'])
    minus = tuple(Fraction(int(value,16), scale) for value in endpoints['k_J_minus_one'])
    assert 0 < plus[0] < plus[1] < 1
    assert 0 < minus[0] < minus[1] < 1
    full = 1 + Fraction(1, 36**48)
    star_ratio = tuple((plus[i]**6+minus[i]**6)/full for i in (0,1))
    star_deficit = (1-star_ratio[1], 1-star_ratio[0])
    assert binary(-830) < star_deficit[0] < star_deficit[1] < binary(-829)
    vacuum_signs = 36**4//3-4*36**3//3-2
    assert vacuum_signs == 497662 == supplied['vacuum_selected_signs']
    # For 0<u<1 and integer k>1: ku/(1+ku)<1-(1-u)^k<ku.
    vacuum_deficit = (vacuum_signs*star_deficit[0]/(1+vacuum_signs*star_deficit[0]),
                      vacuum_signs*star_deficit[1])
    assert binary(-811) < vacuum_deficit[0] < vacuum_deficit[1] < binary(-810)
    assert binary(-1622) < vacuum_deficit[0]**2
    assert vacuum_deficit[1]**2 < binary(-1620)
    star_coarse = coarse_interval(star_deficit, -830)
    vacuum_coarse = coarse_interval(vacuum_deficit, -811)
    assert (star_coarse['lower_numerator'], star_coarse['upper_numerator']) == (
        1677341674, 1677341675)
    assert (vacuum_coarse['lower_numerator'], vacuum_coarse['upper_numerator']) == (
        1592157769, 1592157770)
    return {'period':36, 'cutoff':228, 'precision_bits':4096,
            'vacuum_selected_signs':vacuum_signs,
            'retained_character_labels':list(range(229)),
            'one_star_relative_deficit':star_coarse,
            'vacuum_mean_relative_deficit':vacuum_coarse,
            'vacuum_mean_relative_deficit_strict_binary_endpoints':[-811,-810],
            'squared_relative_deficit_strict_binary_endpoints':[-1622,-1620],
            'boundary_data':'compatible aligned vacuum stars only',
            'remaining_marked_weight_error_evaluated':False,
            'remaining_gauge_integral_evaluated':False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt', action='store_true')
    args = parser.parse_args()
    result = {
        'passed':True,
        'human_operator':'Li Botao',
        'author':'ChatGPT, GPT-6 Astra Pro, /root',
        'input_commit':INPUT,
        'input_tree':'dd2d335aa89241f018e3f607e496b88f7d113a50',
        'primary_exact_method_groups':1,
        'primary_group_names':['complete covariance subtraction and actual conditional vacuum mean'],
        'algebra':algebra(),
        'conditional_interval':interval(),
        'proof_sha256':digest(HERE/'complete_vacuum_mean_integration.md'),
        'script_sha256':digest(Path(__file__).resolve()),
        'dependency':{'path':DEPENDENCY, 'sha256':DEPENDENCY_SHA256},
        'physical_signed_centers_evaluated':0,
        'physical_current_margin_certified':False,
        'physical_origin_exclusion_certified':False,
        'physical_numerator_endpoints_certified':False,
        'original_admissible_small_ratio_sequence_obtained':False,
        'actual_c2_normalization_replaced':False,
        'reviewed_score':'1011/25',
        'new_completion_credit':0,
    }
    output = HERE/'vacuum_mean_integration_receipt.json'
    if args.write_receipt:
        output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        assert result == json.loads(output.read_text())
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
