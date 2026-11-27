#!/usr/bin/env python3
"""Exact finite checks for the constructed complete-reference critical chart.

The written proof establishes all-period bounds. The N=12 fixture retains
the complete spatial grid and all temporal positions; it is not claimed to
satisfy the theorem's large-period threshold or an interacting comparison.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.util
from itertools import product
import json
from pathlib import Path
import sys

import sympy as s

# Exact full-grid rational values can have more than 4,300 decimal digits.
# Retain those values in the certificate instead of replacing them by floats.
sys.set_int_max_str_digits(0)

ROOT = Path(__file__).resolve().parent
COUNTS = Counter()
DETAILS = {}


def check(condition, family):
    if not condition:
        raise AssertionError(family)
    COUNTS[family] += 1


def zero(value, family):
    check(s.cancel(s.expand(value)) == 0, family)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def imported_sources():
    records = json.loads((ROOT/'source_registry.json').read_text())
    for row in records:
        data = (ROOT/row['file']).read_bytes()
        check(len(data) == row['bytes'], 'immutable_source_byte_count')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable_source_sha256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == row['git_blob'], 'immutable_source_git_blob')
        check(row['ref'] == '85a71d868a5a6b88578bade39c07d9ea1f82cf40',
              'immutable_scientific_parent')
    DETAILS['imported_sources'] = len(records)


def complete_quotient_and_bounds():
    m = s.symbols('m', real=True)
    c1, c2, tau1, tau2, s1, s2 = [s.Function(name)(m)
                                  for name in ['c1','c2','tau1','tau2','s1','s2']]
    mu = ((1+m)-(1+m)**-1)/2
    determinant = c1*tau2-c2*tau1
    numerator = s2*tau1-s1*tau2
    residual = (s2+mu*c2)*tau1-(s1+mu*c1)*tau2
    zero(numerator-mu*determinant-residual, 'original_full_mass_residual_identity')
    zero(s.diff(mu,m)-(1+(1+m)**-2)/2, 'exact_elementary_mass_slope')
    zero(s.diff(mu,m,2)+(1+m)**-3, 'exact_elementary_mass_curvature')
    zero(m-mu-m*m/(2*(1+m)), 'bare_mass_replacement_residual')

    A=s.Function('numerator')(m); D=s.Function('denominator')(m)
    zero(s.diff(A/D,m)-(s.diff(A,m)/D-A*s.diff(D,m)/D**2),
         'complete_first_quotient_rule')
    zero(s.diff(A/D,m,2)-(s.diff(A,m,2)/D
         -2*s.diff(A,m)*s.diff(D,m)/D**2-A*s.diff(D,m,2)/D**2
         +2*A*s.diff(D,m)**2/D**3), 'complete_second_quotient_rule')
    R=s.symbols('R',nonnegative=True)
    zero(32*(1+R)**2-(32+64*R+32*R**2),
         'second_coefficient_complete_multiplicity')

    cap=Fraction(1,2592)
    check(Fraction(2,1)/(1-cap) == Fraction(5184,2591), 'entire_log_mass_window')
    check(Fraction(5184,2591)<3, 'entire_log_mass_window_below_three')
    check(2+cap<4*(1-cap)**2, 'elementary_mass_slope_uniform_price')
    check(Fraction(2,10**37)<cap, 'actual_period_implies_signed_cap')
    numerator_budget=2*(27*10**18)*(12*10**14)*25000*9
    check(numerator_budget==14580000000000000000000000000000000000000,
          'complete_residual_quotient_integer_price')
    check(numerator_budget<2*10**40,'complete_residual_quotient_rounding')
    denominator_budget=3*10**24*4*25000*9
    check(denominator_budget==27*10**29<3*10**30,
          'complete_relative_denominator_series_price')
    slope_error=Fraction(4,10**37)+Fraction(8*10**40*(1+3*10**30),10**74)
    check(slope_error<Fraction(1,100), 'strict_one_percent_full_slope_margin')

    w,p2=s.symbols('w p2',nonnegative=True)
    scalar=(w*w+p2)/(2*(1+w))
    zero(w*w-scalar-((w*w-p2)+2*w**3)/(2*(1+w)),
         'complete_zero_mass_scalar_positive_remainder')
    K5=5557831965081600
    K6=3508782788121722880
    tau_price=768*K6+336*K5
    check(tau_price==2696612612817750589440,'complete_tau2_zero_integer_price')
    check(tau_price<3*10**21,'complete_tau2_zero_rounding')
    check(12*Fraction(1,2)*8*16==768,'complete_tau2_temporal_image_price')
    check(12*Fraction(1,2)*7*2*4==336,'complete_tau2_second_image_price')
    zero_price=25000*(5*10**22*3*10**14+Fraction(10**18*3*10**21,10**12))
    check(zero_price==375000000075000000000000000000000000000000,
          'complete_zero_mass_bias_integer_price')
    check(zero_price<4*10**41,'complete_zero_mass_bias_rounding')
    check(8*10**41<10**111,'constructed_left_endpoint_in_original_window')
    check(4-Fraction(99,100)*8==-Fraction(98,25),
          'strict_constructed_negative_endpoint')
    check(Fraction(1,1)/Fraction(101,100)==Fraction(100,101),
          'constructed_center_relative_lower')
    check(Fraction(1,1)/Fraction(99,100)==Fraction(100,99),
          'constructed_center_relative_upper')
    check(128*10**82+64*10**81*(1+3*10**30)<2*10**113,
          'constructed_center_six_power_error')
    check(Fraction(99,100)>0 and Fraction(101,100)>Fraction(99,100),
          'two_recentered_endpoint_signs')
    DETAILS['constants']={
        'period_threshold':10**37,
        'slope_lower':'99/100','slope_upper':'101/100',
        'exact_slope_error_at_threshold':str(slope_error),
        'tau2_zero_integer_price':tau_price,
        'zero_mass_bias_integer_price':int(zero_price),
        'constructed_left_endpoint_numerator':-8*10**41,
        'center_six_power_error_numerator':2*10**113,
    }


def full_spatial_mass_fixture():
    # The immutable parent supplies exact Q(sqrt(3)) arithmetic and a complete
    # 36-plane-pair Clifford trace replay. No lattice source is selected out.
    path=ROOT/'sources/verify_complete_reference_gram.py'
    spec=importlib.util.spec_from_file_location('b08_pinned_complete_gram',path)
    old=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    old.complete_source_traces()
    for family,count in old.COUNTS.items():
        COUNTS['pinned_complete_trace_'+family]+=count
    Jet=old.Jet; F=old.FIELD; FZERO=old.FZERO

    def jzero(value,family):
        for coefficient in Jet(value).c:
            check(coefficient==FZERO,family)

    N,t=12,4
    cosines=[s.Integer(1),s.sqrt(3)/2,s.Rational(1,2),s.Integer(0),
             s.Rational(-1,2),-s.sqrt(3)/2,s.Integer(-1)]
    classes=[0,1,2,3,4,5,6,5,4,3,2,1]
    groups=Counter(tuple(sorted(classes[n] for n in momentum))
                   for momentum in product(range(N),repeat=3))
    check(sum(groups.values())==N**3,'every_original_spatial_mode_retained')
    check(len(groups)==84,'exact_complete_spatial_multiplicities')
    centers=[s.Rational(-1,2592),s.Integer(0),s.Rational(1,2592)]
    names=['c1','c2','tau1','tau2','s1','s2','dc1','dc2']
    totals={mass:{name:Jet(0) for name in names} for mass in centers}
    harmonic={mass:{name:Jet(0) for name in names} for mass in centers}
    contact_checked=False
    for key,multiplicity in sorted(groups.items()):
        v=[Jet(1-F.from_sympy(cosines[index])) for index in key]
        w=sum(v,Jet(0));p2=sum((a*a for a in v),Jet(0));p3=sum((a**3 for a in v),Jet(0))
        S2=2*w-p2;cb=1+w
        E=(w+2)*(2*w-w*w/2+p2/2)
        B=4*w-w*w-p2+(w*p2-p3)/2
        if key!=(0,0,0):
            Tb,Ub=old.chebyshev(cb,N)
            G=[(Ub[N-u]+Ub[u])/(2*(Tb[N]-1)) for u in range(N)]
            R=[Jet(0)]+[(Tb[N-u]-Tb[u])/(2*(Tb[N]-1)) for u in range(1,N)]
        for mass in centers:
            m=Jet((mass,1,0));a=1+m;b=a+w;cf=(b*b+1+S2)/(2*b)
            scalar=b-cf;mu=(a-1/a)/2
            Tf,Uf=old.chebyshev(cf,N)
            H=[(Uf[N-u]-Uf[u])/(2*b*(Tf[N]+1)) for u in range(N)]
            U=[Jet(0)]+[(Tf[N-u]+Tf[u])/(2*b*(Tf[N]+1)) for u in range(1,N)]
            V=[scalar*H[u]+int(u==0)/(2*b) for u in range(N)]
            for u in range(N):
                jzero(2*b*cf*H[u]-b*(old.continued(H,u+1,-1)+old.continued(H,u-1,-1))
                      -int(u==0),'complete_temporal_inverse_and_two_mass_coefficients')
            if not contact_checked:
                scalar_equation=(b*V[0]+S2*H[0]
                   -(V[1]-V[N-1])/2+(U[1]+U[N-1])/2-1)
                jzero(scalar_equation,'actual_full_inverse_coincident_contact')
                check(any(q!=FZERO for q in (scalar_equation-s.Rational(1,2)).c),
                      'deleted_mass_contact_negative_control')
                contact_checked=True
            if key==(0,0,0):
                def c1(u):return -12*scalar*H[u]/N
                def c2(u):return 36*U[u]/N
                def T1(u):return 24*U[u]/N
                def T2(u):return -24*scalar*H[u]/N
                def S1(u):return -12*U[u]/N
                def S2source(u):return 36*scalar*H[u]/N
            else:
                def c1(u):return 12*(B-E)*scalar*G[u]*H[u]
                def c2(u):return 12*((E+B)*G[u]*U[u]+2*B*R[u]*H[u])
                def T1(u):return 12*(E*G[u]*U[u]+B*R[u]*H[u])
                def T2(u):return -12*E*scalar*G[u]*H[u]
                def S1(u):return 12*(B-E)*G[u]*U[u]
                def S2source(u):return 12*(E+B)*scalar*G[u]*H[u]
            for u in [t-1,t,t+1]:
                jzero(S1(u)-c2(u)+2*T1(u),'complete_first_current_identity')
                jzero(S2source(u)-c1(u)+2*T2(u),'complete_second_current_identity')
            values={'c1':c1(t),'c2':c2(t),
                    'tau1':(T1(t+1)-T1(t-1))/2,
                    'tau2':(T2(t+1)-T2(t-1))/2,
                    's1':(S1(t+1)-S1(t-1))/2,
                    's2':(S2source(t+1)-S2source(t-1))/2,
                    'dc1':(c1(t+1)-c1(t-1))/2,
                    'dc2':(c2(t+1)-c2(t-1))/2}
            if key==(0,0,0):
                for i in [1,2]:
                    jzero(values['s'+str(i)]+mu*values['c'+str(i)],
                          'entire_harmonic_mass_residual_cancellation')
                    jzero(values['s'+str(i)]+m*values['c'+str(i)]
                          -m*m*values['c'+str(i)]/(2*a),
                          'exact_harmonic_bare_mass_replacement_residual')
                if mass==0:
                    check(values['tau2'].c[0]==FZERO,'zero_mass_harmonic_tau2_exact_zero')
                    check(values['tau2'].c[1]!=FZERO,
                          'zero_mass_harmonic_tau2_mass_mark_retained')
            factor=s.Rational(multiplicity,N**3)
            for name in names:
                totals[mass][name]+=factor*values[name]
                if key==(0,0,0):harmonic[mass][name]+=factor*values[name]

    details=[]
    for mass in centers:
        q=totals[mass];m=Jet((mass,1,0));mu=((1+m)-1/(1+m))/2
        determinant=q['c1']*q['tau2']-q['c2']*q['tau1']
        numerator=q['s2']*q['tau1']-q['s1']*q['tau2']
        residual=(q['s2']+mu*q['c2'])*q['tau1']-(q['s1']+mu*q['c1'])*q['tau2']
        ward=numerator/determinant
        jzero(ward-mu-residual/determinant,'actual_full_grid_mass_chart_identity')
        jzero(q['dc1']-q['s2']-2*q['tau2'],'actual_full_grid_first_centered_current')
        jzero(q['dc2']-q['s1']-2*q['tau1'],'actual_full_grid_second_centered_current')
        expected=[numerator.c[0]/determinant.c[0],
                  numerator.c[1]/determinant.c[0]
                  -numerator.c[0]*determinant.c[1]/determinant.c[0]**2,
                  numerator.c[2]/determinant.c[0]
                  -numerator.c[1]*determinant.c[1]/determinant.c[0]**2
                  -numerator.c[0]*determinant.c[2]/determinant.c[0]**2
                  +numerator.c[0]*determinant.c[1]**2/determinant.c[0]**3]
        for actual,value in zip(ward.c,expected):
            check(actual==value,'independent_complete_quotient_mass_coefficients')
        check(old.exact_field_sign(determinant.c[0])>0,'actual_complete_reference_determinant_positive')
        for name in names:
            for coefficient in q[name].c:
                check(len(coefficient.to_list())<=1,'complete_grid_radical_cancellation')
        if mass==0:
            check(old.exact_field_sign(ward.c[0])>0,'original_zero_mass_bias_strictly_positive')
            check(old.exact_field_sign(q['tau2'].c[0])>0,'nonzero_spatial_tau2_not_deleted')
            check(old.exact_field_sign(F.convert(3*10**21)-q['tau2'].c[0]*N**8)>0,
                  'actual_full_tau2_zero_price')
            without={name:q[name]-harmonic[mass][name] for name in names}
            missing=(without['s2']*without['tau1']-without['s1']*without['tau2'])/(
                without['c1']*without['tau2']-without['c2']*without['tau1'])
            check(any(x!=y for x,y in zip(ward.c,missing.c)),
                  'deleted_harmonic_mass_chart_negative_control')
        details.append({'mass':str(mass),
                        'ward_mass_coefficients':[str(F.to_sympy(x)) for x in ward.c],
                        'determinant_positive':True})
    DETAILS['complete_fixture']={
        'period':N,'time':t,'spatial_modes':N**3,'temporal_positions':N,
        'full_fine_majorana_coordinates':12*N**4,'spinor_positions':4,'adjoint_colors':3,
        'clover_planes':6,'complete_plane_pairs':36,'exact_spatial_classes':len(groups),
        'mass_coefficient_orders':[0,1,2],'all_harmonic_terms_retained':True,
        'scope':'Complete finite reference identity check, not the large-period theorem or interacting matching.',
        'evaluations':details,
    }


def run():
    imported_sources()
    complete_quotient_and_bounds()
    full_spatial_mass_fixture()
    return {
        'status':'PASS','author':'ChatGPT, GPT-6 Astra Pro, /root/b08_tuned_reference',
        'human_operator':'Li Botao','date_local':'2026-11-27','timezone':'Asia/Shanghai',
        'scientific_parent':'85a71d868a5a6b88578bade39c07d9ea1f82cf40',
        'main_inspected':'d752d60d42443378ada25f04e6d5d80e5b13b9bc',
        'exact_checks':sum(COUNTS.values()),'families':dict(COUNTS),'details':DETAILS,
        'sha256':{'proof':sha256(ROOT/'constructed_reference_mass_chart.md'),
                  'verifier':sha256(Path(__file__)),
                  'source_registry':sha256(ROOT/'source_registry.json')},
        'scope':'Complete compact-reference quantitative critical chart; no interacting additive-mass matching.',
        'physical_mass_gap_assumed':False,'b08_status':'open','accepted_wilson_score':40,
    }


def main():
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write',action='store_true')
    group.add_argument('--check',action='store_true')
    args=parser.parse_args()
    result=run()
    path=ROOT/'constructed_reference_mass_chart_certificate.json'
    if args.write:path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    elif json.loads(path.read_text())!=result:raise AssertionError('frozen certificate mismatch')
    print(json.dumps({'status':'PASS','exact_checks':result['exact_checks'],
                      'spatial_modes':12**3,'fine_majorana_coordinates':12*12**4},sort_keys=True))


if __name__=='__main__':main()
