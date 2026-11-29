#!/usr/bin/env python3
"""Independent rational-series and Haar replay of the character packet.

This code does not import the author's verifier. It consumes the complete
exported tensor-fixture polynomials, which are separately checked against
their Pfaffian construction by the tensor packet.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from math import comb, factorial, prod, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
COUNT = 0


def require(condition):
    global COUNT
    COUNT += 1
    assert condition


def character(number):
    # Closed binomial formula, independent of the author's recurrence.
    return {number-2*k: (-1)**k*comb(number-k,k)*2**(number-2*k)
            for k in range(number//2+1)}


@lru_cache(None)
def haar(powers):
    if any(x % 2 for x in powers):
        return F(0)
    halves = tuple(x//2 for x in powers)
    double_factorials = prod(prod(range(1,2*x,2)) for x in halves)
    return F(double_factorials,2**sum(halves)*factorial(sum(halves)+1))


def coefficient(poly, number):
    return sum((value*weight*haar((powers[0]+degree,)+powers[1:])
                for powers,value in poly.items()
                for degree,weight in character(number).items()),F(0))


def multiply(first,second):
    result=defaultdict(F)
    for a,x in first.items():
        for b,y in second.items():
            result[tuple(i+j for i,j in zip(a,b))] += x*y
    return {key:value for key,value in result.items() if value}


def log_bounds(value):
    parameter=(value-1)/(value+1)
    terms=80
    lower=2*sum((parameter**(2*k+1)/F(2*k+1) for k in range(terms)),F(0))
    return lower,lower+2*parameter**(2*terms+1)/(F(2*terms+1)*(1-parameter**2))


def beta_bounds():
    two=log_bounds(F(2));nine_four=log_bounds(F(9,4))
    low,high=16*two[0]+4*nine_four[0],16*two[1]+4*nine_four[1]
    denominator=10**28
    return F((low*denominator).__floor__(),denominator),F((high*denominator).__ceil__(),denominator)


@lru_cache(None)
def coefficient_bounds(number, terms=120):
    low,high=beta_bounds()
    def partial(beta):
        term=(beta/2)**number/F(factorial(number+1))
        result=term
        for order in range(1,terms):
            term*=beta**2/F(4*order*(order+number+1))
            result+=term
        omitted=term*beta**2/F(4*terms*(terms+number+1))
        ratio=beta**2/F(4*(terms+1)*(terms+number+2))
        return result,omitted/(1-ratio)
    lower,_=partial(low);upper,remainder=partial(high)
    factor=F(number+1,36**4)
    return factor*lower,factor*(upper+remainder)


def weighted_bounds(coefficients):
    low,high=F(0),F(0)
    for number,value in coefficients.items():
        ends=coefficient_bounds(number)
        if value<0: ends=ends[::-1]
        low+=value*ends[0];high+=value*ends[1]
    return low,high


def force_series_check():
    checked=0
    def add(target,beta_power,x_power,value):
        if 0<=beta_power<=24 and value:
            target[(beta_power,x_power)]+=value
    def bessel(number):
        return [(2*k+number,F(1,2**(2*k+number)*factorial(k)*factorial(k+number)))
                for k in range(14) if 2*k+number<=25]
    for cutoff in range(17):
        residual=defaultdict(F)
        for n in range(cutoff+1):
            for beta_power,value in bessel(n+1):
                for x_power,weight in character(n).items():
                    add(residual,beta_power-1,x_power-1,2*(n+1)*value*x_power*weight)
                    add(residual,beta_power,x_power,-2*(n+1)*value*weight)
        for order,char_number in ((cutoff+1,cutoff+1),(cutoff+2,cutoff)):
            for beta_power,value in bessel(order):
                for x_power,weight in character(char_number).items():
                    add(residual,beta_power,x_power-1,value*x_power*weight)
        for value in residual.values():
            require(value==0);checked+=1
    return {'cutoffs':17,'series_order':24,'zero_coefficients':checked}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write-receipt',action='store_true');args=parser.parse_args()
    character_dir=HERE.parent/'character'
    source_path=HERE.parent/'tensor'/'complete_source_polynomials.json'
    sources=json.loads(source_path.read_text())['auxiliary_scalar_readouts']
    polynomials={name:{tuple(term['powers']):F(term['coefficient']) for term in terms}
                 for name,terms in sources.items()}
    receipt=json.loads((character_dir/'structured_character_certificate.json').read_text())
    fixture=next(x for x in receipt['groups'] if x['name']=='complete_auxiliary_one_link_character_contraction')
    recomputed={}
    for name,poly in polynomials.items():
        recomputed[name]=(poly,fixture['sources'][name])
    for key,item in fixture['thirteen_weighted_bilinears'].items():
        first,second=key.split('__')
        recomputed[key]=(multiply(polynomials[first],polynomials[second]),item)
    all_bounds={}
    for name,(poly,expected) in recomputed.items():
        result={n:coefficient(poly,n) for n in range(15)}
        result={n:v for n,v in result.items() if v}
        require({str(n):str(v) for n,v in result.items()}==expected['character_coefficients'])
        bounds=weighted_bounds(result)
        all_bounds[name]=bounds
        stated=expected['weighted_interval'];denominator=int(stated['common_denominator'])
        require(F(stated['integer_lower'],denominator)<=bounds[0])
        require(bounds[1]<=F(stated['integer_upper'],denominator))
    beta=beta_bounds()
    require((16*beta[0]).__ceil__()-2==(16*beta[1]).__ceil__()-2==228)
    tail_first=230*coefficient_bounds(229,60)[1]
    tail_ratio=beta[1]*231/F(2*230**2)
    tail=tail_first/(1-tail_ratio)
    require(tail<F(1,36**128))
    require(12*36**4*tail<F(1,36**123))
    auxiliary_tail=17*coefficient_bounds(16)[1]/(1-beta[1]*18/F(2*17**2))
    auxiliary_current_square=coefficient(multiply(polynomials['fixture_c2'],polynomials['fixture_c2']),0)
    auxiliary_norm_upper=isqrt(auxiliary_current_square.__ceil__())+1
    auxiliary_current_lower=all_bounds['fixture_c2'][0]-auxiliary_tail*auxiliary_norm_upper
    require(auxiliary_current_lower>0)
    reported_current=fixture['auxiliary_current_lower_bound_from_same_Haar_norm']
    require(F(reported_current['integer_lower'],int(reported_current['common_denominator']))<=auxiliary_current_lower)
    def product(first,second):
        values=[x*y for x in first for y in second]
        return min(values),max(values)
    def difference(first,second):
        return first[0]-second[1],first[1]-second[0]
    auxiliary_numerator=difference(product(all_bounds['fixture_s2'],all_bounds['fixture_tau1']),
                                   product(all_bounds['fixture_s1'],all_bounds['fixture_tau2']))
    auxiliary_determinant=difference(product(all_bounds['fixture_c1'],all_bounds['fixture_tau2']),
                                     product(all_bounds['fixture_c2'],all_bounds['fixture_tau1']))
    require(auxiliary_determinant[0]>0)
    require(auxiliary_numerator[0]>3*auxiliary_determinant[1])
    require(auxiliary_numerator[1]<4*auxiliary_determinant[0])
    force=force_series_check()
    result={'reviewer':'ChatGPT, GPT-6 Astra Pro, /root/signed_centers_39',
            'input_commit':'0325a3c896573496f97788d120467392999c42d0',
            'reviewed_proof_sha256':hashlib.sha256((character_dir/'structured_character_tail.md').read_bytes()).hexdigest(),
            'reviewed_verifier_sha256':hashlib.sha256((character_dir/'verify_structured_character.py').read_bytes()).hexdigest(),
            'reviewed_certificate_sha256':hashlib.sha256((character_dir/'structured_character_certificate.json').read_bytes()).hexdigest(),
            'input_complete_source_polynomial_sha256':hashlib.sha256(source_path.read_bytes()).hexdigest(),
            'independent_assertions':COUNT,'weighted_polynomials_recomputed':19,
            'character_coefficients_recomputed':115,'all_nonthrown_source_coefficients_real':True,
            'force_boundary_independent_series':force,'beta36_cutoff':228,
            'raw_tail_below':'36^-123','physical_endpoint_data':0,
            'auxiliary_current_stopping_cutoff':15,
            'auxiliary_ratio_strictly_between':['3','4'],
            'acceptance_increment':'0','author_verifier_imported':False}
    encoded=json.dumps(result,indent=2,sort_keys=True)+'\n'
    path=HERE/'character_independent_review_receipt.json'
    if args.write_receipt:path.write_text(encoded)
    else:require(path.read_text()==encoded)
    print(encoded)


if __name__=='__main__':main()
