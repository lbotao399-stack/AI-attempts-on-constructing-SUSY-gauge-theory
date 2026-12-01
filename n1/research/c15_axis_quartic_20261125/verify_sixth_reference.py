#!/usr/bin/env python3
"""Independent exact check of the fixed-ell quartic-reference sixth mismatch.

Actual sixth coefficients are inputs independently reviewed in
sixth_order_review.md, using axis_sixth_certificate.json Git blob
9ee067c975b7f4c2fd5e97a4d039225240c37385 and complete-link certificate blob
fb4806ce3c8d0b8573294fb56df47455c0d790da.
This script separately computes the reference and exact cancellation.
"""
import json
import sympy as S

t,ell=S.symbols('t ell',real=True)
p,w=S.symbols('p w',real=True)
P=(-44177*(p**4+w**4)+158024*(p**3*w+p*w**3)-228180*p*p*w*w)/3779136

def coeff(expr,degree):
    return S.expand(S.series(expr,t,0,degree+1).removeO()).coeff(t,degree)

def reference(y,K,actual6):
    F=[y[(x+1)%len(y)]-y[x] for x in range(len(y))]
    filtered=[K*v for v in F]
    actual4=sum(P.subs({p:filtered[x-1],w:filtered[x]}) for x in range(len(y)))
    delta4=0
    for x in range(len(y)):
        v=F[x]
        direction=P.subs({p:filtered[x-1],w:filtered[x]})+filtered[x]*v**3/24-v**4/32
        orthogonal=P.subs({p:v,w:v})+v**4/24-v**4/32
        overlap=(1-S.Rational(1,81))*v**4/96
        assert S.simplify(orthogonal-overlap)==0
        delta4+=direction+orthogonal-overlap
    nonzero=[v for v in F if v]
    magnitude=abs(nonzero[0])
    assert all(abs(v)==magnitude for v in nonzero)
    half=magnitude/2
    old=2*len(nonzero)*(K*S.sin(half*t)**2+(1-S.cos(half*t))**2)
    # For these equal-magnitude profiles, every damped curvature is its
    # original linear curvature times this same scalar factor divided by t.
    damping=S.sin(half*t)/(half*(1+4*ell*S.sin(half*t)**2))
    correction=delta4*damping**4
    assert S.simplify(coeff(old+correction,4)-actual4)==0
    repaired6=S.expand(coeff(old+correction,6))
    return dict(
        old2=coeff(old,2),old4=coeff(old,4),old6=coeff(old,6),
        actual4=actual4,delta4=S.factor(delta4),
        delta6=S.expand(coeff(correction,6)),repaired6=repaired6,
        actual6=actual6)

A=reference([S.Integer(1),S.Integer(-1)],S.Rational(27,119),
            S.Rational(39747622863,3379315417784390))
B=reference([S.Integer(1),-S.Rational(1,2),-S.Rational(1,2)],S.Rational(9,32),
            -S.Rational(10905981723,175921860444160))
assert A['old6']==-S.Rational(451,3570)
assert A['delta4']==-S.Rational(142714816,200533921)
assert S.expand(A['repaired6']-S.Rational(2283437056,200533921)*ell-S.Rational(698096537,2005339210))==0
single_gap=S.factor(A['repaired6'].subs(ell,1)-A['actual6'])
assert single_gap==S.Rational(3965590897309056,337931541778439)>0

assert B['old6']==-S.Rational(1701,81920)
assert B['delta4']==-S.Rational(27353133,134217728)
assert S.expand(B['repaired6']-S.Rational(246178197,134217728)*ell-S.Rational(298820259,5368709120))==0

# Replicating A three times and B twice gives period six. Scaling by 1/2
# and 2/3 makes every nonzero flux magnitude one. Division by counts six
# and four leaves the following exact normalized weights at degree six.
gap=S.expand((A['actual6']-A['repaired6'])/128-S.Rational(32,729)*(B['actual6']-B['repaired6']))
gap_ell=-S.Rational(7104764066755,841100226985984)
gap_constant=-S.Rational(2745244749468437684880229,10032110808596950000418684928)
assert S.expand(gap-gap_ell*ell-gap_constant)==0
assert gap_ell<0 and gap_constant<0
quadratic_difference=A['old2']/8-S.Rational(2,9)*B['old2']
assert quadratic_difference==-S.Rational(207,7616)

def strings(record):
    return {key:str(S.factor(value)) for key,value in record.items()}

print(json.dumps({
    'period_two':strings(A),
    'period_three':strings(B),
    'period_two_repaired_minus_actual_sixth_at_ell_one':str(single_gap),
    'normalized_quadratic_difference':str(quadratic_difference),
    'normalized_actual_minus_repaired_sixth_coefficient_ell':str(gap_ell),
    'normalized_actual_minus_repaired_sixth_constant':str(gap_constant),
    'scope':'Fixed ell; exact scalar reference mismatch. No C15 closure or coupling-dependent-ell theorem.'
},indent=2,sort_keys=True))
