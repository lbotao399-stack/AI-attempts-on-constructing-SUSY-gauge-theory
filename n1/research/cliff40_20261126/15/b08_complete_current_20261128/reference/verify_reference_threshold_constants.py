#!/usr/bin/env python3
"""Exact constants used in the complete reference endpoint theorem."""
from fractions import Fraction
from math import factorial
from pathlib import Path
import argparse,json

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    checks=[]
    def check(name,condition,value=None):
        assert condition,name
        checks.append({'name':name,'passed':True,'exact_value':None if value is None else str(value)})
    scalar_upper=Fraction(1,5000)-Fraction(2,2592)+Fraction(1,2592**2)
    check('complete_negative_scalar_excludes_w_below_1_over_100',scalar_upper==Fraction(-2399567,4199040000) and scalar_upper<0,scalar_upper)
    check('boson_frequency_threshold',Fraction(200,199)<Fraction(101,100),Fraction(200,199))
    check('negative_zero_mode_sinh',Fraction(5183,13431744)>Fraction(1,3000),Fraction(5183,13431744))
    check('positive_zero_mode_sinh',Fraction(5185,13442112)>Fraction(1,3000),Fraction(5185,13442112))
    check('positive_zero_mode_b_square',Fraction(2593,2592)**2<4,Fraction(2593,2592)**2)
    check('negative_zero_mode_b_square',Fraction(2591,2592)**2<1,Fraction(2591,2592)**2)
    check('full_gradient_constant',7*53+7*53==742<2**10,742)
    check('electric_clover_bound',8*3*4==96,96)
    check('magnetic_clover_bound',3*2==6,6)
    check('full_r_bound',7*3000==21000,21000)
    check('complete_E_sum_constant',96*2**13+48<2**31,96*2**13+48)
    check('complete_B_sum_constant',6*2**13+24<2**31,6*2**13+24)
    check('complete_Br_sum_constant',6*21000*2**13<2**31,6*21000*2**13)
    check('complete_original_bracket',6+96+102==204<2**8,204)
    check('positive_double_sum_constant',2**13*2**31*2**8==2**52,2**52)
    check('negative_zero_pair_margin',Fraction(144,3000**2*8)==Fraction(1,500000),Fraction(144,3000**2*8))
    check('positive_zero_pair_margin',Fraction(144,3000**2*4*8)==Fraction(1,2000000),Fraction(144,3000**2*4*8))
    check('negative_thermal_factor_at_threshold',Fraction(2*9000,3*2592)>1,Fraction(2*9000,3*2592))
    check('positive_thermal_factor_at_threshold',Fraction(2*9000,3*2593)>1,Fraction(2*9000,3*2593))
    tail=Fraction(10**6*2**52*30**64*factorial(64),9000**54)
    check('all_period_tail_dominated_from_9000',tail<1,tail)
    check('negative_remainder_margin',Fraction(1,500000)-Fraction(1,1000000)==Fraction(1,1000000),Fraction(1,1000000))
    result={'input_commit':'a539cdbd386742764ec36ba1e963eb8bededdca7','human_operator':'Li Botao','author':'ChatGPT, GPT-6 Astra Pro, /root/physical_sign_4050','primary_group':'complete_reference_endpoint_tail_and_zero_mode_constants','primary_group_count':1,'all_passed':True,'assertions':checks,'assertion_count_not_additional_theorems':len(checks),'scope':'Finite rational constants in the written all-period reference theorem; not positive-coupling physical signs'}
    args.output.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'all_passed':True,'primary_groups':1,'internal_assertions':len(checks),'output':str(args.output)}))
if __name__=='__main__':main()
