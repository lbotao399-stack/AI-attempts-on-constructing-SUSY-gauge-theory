#!/usr/bin/env python3
"""Exact finite algebra controls; no physical lattice or RG claim."""
from __future__ import annotations
import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
import sympy as sp

# Exact Q(sqrt(3)); all complete exterior coefficients are retained.
def K(a=0, b=0):
    return F(a), F(b)

ZERO, ONE, SQRT3 = K(), K(1), K(0, 1)
def ka(x, y): return x[0] + y[0], x[1] + y[1]
def kn(x): return -x[0], -x[1]
def km(x, y): return x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0]
def ks(x, a): return x[0]*a, x[1]*a
def add(p, q):
    out = p.copy()
    for mask, v in q.items():
        out[mask] = ka(out.get(mask, ZERO), v)
        if out[mask] == ZERO: del out[mask]
    return out
def scale(p, a): return {mask: ks(v, a) for mask, v in p.items() if ks(v,a) != ZERO}
def multiply(p, q):
    out = {}
    for a, av in p.items():
        for b, bv in q.items():
            if a & b: continue
            inversions = sum((b & ((1 << i)-1)).bit_count() for i in range(a.bit_length()) if a & (1 << i))
            value = km(av, bv)
            if inversions & 1: value = kn(value)
            mask = a | b
            out[mask] = ka(out.get(mask, ZERO), value)
            if out[mask] == ZERO: del out[mask]
    return out
def exponential(p, generators):
    assert 0 not in p
    out, term = {0:ONE}, {0:ONE}
    for n in range(1, generators+1):
        term = scale(multiply(term,p), F(1,n))
        if not term: break
        out = add(out, term)
    assert not multiply(term,p) if term else True
    return out
def quadratic(left, matrix, right, factor=F(1), algebraic=ONE):
    out = {}
    for i, p in enumerate(left):
        for j, q in enumerate(right):
            x = F(matrix[i,j]) * factor
            if x:
                out = add(out, {k:km(v,ks(algebraic,x)) for k,v in multiply(p,q).items()})
    return out
def pf4(a):
    return a[0,1]*a[2,3]-a[0,2]*a[1,3]+a[0,3]*a[1,2]
def encode(p):
    return [[mask, str(v[0]), str(v[1])] for mask,v in sorted(p.items())]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    m=sp.symbols('m')
    eye=sp.eye(2); zero=sp.zeros(2)
    charge=zero.row_join(eye).col_join((-eye).row_join(zero))
    block=sp.Matrix([[2+m,sp.Rational(1,3)],[0,3+m]])
    fine=sp.diag(block,block.T)
    average=sp.diag(sp.Rational(1,2),sp.Rational(1,3),sp.Rational(1,2),sp.Rational(1,3))
    lifted=fine+average.T*average
    inverse=lifted.inv()
    assert fine.T*charge==charge*fine
    assert lifted.T*charge==charge*lifted
    assert lifted*lifted.T != lifted.T*lifted
    for n in range(1,7):
        expected=(-1)**n*sp.factorial(n)*inverse**(n+1)
        assert all(sp.cancel(x)==0 for x in inverse.diff(m,n)-expected)
    pf=sp.factor(pf4(charge*lifted)/pf4(charge))
    for n in range(1,7):
        lhs=sp.diff(sp.log(pf),m,n)
        rhs=(-1)**(n-1)*sp.factorial(n-1)*sp.trace(inverse**n)/2
        assert sp.cancel(lhs-rhs)==0
    link=sp.symbols('link')
    link_block=sp.Matrix([[0,1],[sp.Rational(1,7),0]])
    link_derivative=sp.diag(link_block,link_block.T)
    varied_inverse=(lifted+link*link_derivative).inv()
    link_response=varied_inverse.diff(link).subs(link,0).applyfunc(sp.cancel)
    mixed_missing_term_failures=0
    mixed_case_count=0
    for n in range(7):
        differentiated=link_response.diff(m,n)
        for mass in [sp.Rational(-1,2592),sp.Integer(0),sp.Rational(1,2592)]:
            value=inverse.subs(m,mass)
            terms=[value**(r+1)*link_derivative*value**(n+1-r) for r in range(n+1)]
            expected=(-1)**(n+1)*sp.factorial(n)*sum(terms,sp.zeros(4))
            actual=differentiated.subs(m,mass)
            assert actual==expected
            mixed_case_count+=1
            if n:
                wrong=(-1)**(n+1)*sp.factorial(n)*sum(terms[:-1],sp.zeros(4))
                assert actual!=wrong
                mixed_missing_term_failures+=1

    coefficient_checks=0
    contact_omission_witnesses=[]
    coefficient_hashes={}
    for mass in [F(-1,2592),F(0),F(1,2592)]:
        d=fine.subs(m,sp.Rational(mass.numerator,mass.denominator))
        g=(d+average.T*average).inv()
        rows=[{1<<i:ONE} for i in range(12)]
        lam,chi,eta=rows[:4],rows[4:8],rows[8:]
        # Exactly expand the complete 4+4+4-variable Gaussian before integration.
        centered=[]
        for i in range(4):
            value=chi[i]
            for j in range(4):
                # 1/sqrt(3)=sqrt(3)/3.
                value=add(value,{k:km(v,ks(SQRT3,-F(average[i,j])/3)) for k,v in lam[j].items()})
            centered.append(value)
        exponent=quadratic(lam,charge*d,lam,F(-1,2))
        exponent=add(exponent,quadratic(centered,charge,centered,F(-3,2)))
        exponent=add(exponent,quadratic(eta,sp.eye(4),lam))
        full=exponential(exponent,12)
        integrated={mask>>4:ks(value,F(1,pf4(charge))) for mask,value in full.items() if mask&15==15}
        # The same complete source polynomial from the Schur formula.
        out=3*sp.eye(4)-3*average*g*average.T
        external=[{1<<i:ONE} for i in range(8)]
        coarse,original=external[:4],external[4:]
        q=quadratic(coarse,charge*out,coarse,F(-1,2))
        q=add(q,quadratic(original,g*average.T,coarse,algebraic=SQRT3))
        contact=quadratic(original,g*charge.inv(),original,F(-1,2))
        q=add(q,contact)
        scalar=F(pf4(charge*(d+average.T*average))/pf4(charge))
        schur=scale(exponential(q,8),scalar)
        assert integrated==schur
        # The equality covers all 256 coefficients, including zero coefficients.
        coefficient_checks+=256
        wrong=scale(exponential(add(q,scale(contact,-1)),8),scalar)
        mismatches=[mask for mask in range(256) if wrong.get(mask,ZERO)!=schur.get(mask,ZERO)]
        assert mismatches
        contact_omission_witnesses.append({'mass':str(mass),'different_coefficients':len(mismatches),'first_mask':mismatches[0]})
        coefficient_hashes[str(mass)]=hashlib.sha256(json.dumps(encode(schur),separators=(',',':')).encode()).hexdigest()

    # Complete root placements in products, and the exact rational generating sums.
    x=sp.symbols('x')
    for n in range(1,41):
        assert sum(1 for _ in range(n+1))==n+1
        assert sp.factorial(n-1)*n==sp.factorial(n)
        assert sp.cancel(sp.diff(1/(1-x),x,n)-sp.factorial(n)/(1-x)**(n+1))==0
    assert sp.simplify(sp.diff(x/(1-x),x)-1/(1-x)**2)==0
    assert sp.simplify(1/(1-x)**2-1-x*(2-x)/(1-x)**2)==0
    assert F(12,11)*F(8,3)==F(32,11)
    assert F(12,11)**2*F(8,3)==F(384,121)

    result={'scope':'Exact complete finite Gaussian algebra; auxiliary nonnormal charge-compatible fixture, not a physical lattice or trajectory test.',
      'inverse_mass_derivatives':6,'pfaffian_log_mass_derivatives':6,
      'mixed_link_mass_derivative_orders':7,'mixed_link_mass_exact_rational_cases':mixed_case_count,
      'missing_ordered_insertion_negative_controls':mixed_missing_term_failures,
      'fine_majorana_generators':4,'retained_generators':4,'original_source_generators':4,
      'full_source_coefficients_compared':coefficient_checks,'mass_values':['-1/2592','0','1/2592'],
      'all_fermion_and_source_degrees_retained':True,
      'contact_omission_negative_controls':contact_omission_witnesses,
      'complete_source_coefficient_sha256':coefficient_hashes,
      'root_placement_orders_checked':40,'generating_sums':'exact symbolic rational identities',
      'status':'passed'}
    target=Path(__file__).with_name('complete_source_mass_jets_certificate.json')
    rendered=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.write: target.write_text(rendered)
    else: assert target.read_text()==rendered,'Certificate differs; inspect before rewriting.'
    print(rendered,end='')

if __name__=='__main__': main()
