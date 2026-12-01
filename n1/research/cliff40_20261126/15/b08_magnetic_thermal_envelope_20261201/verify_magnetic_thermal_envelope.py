#!/usr/bin/env python3
"""Read-only exact checks for the complete magnetic thermal envelope.

The analytic all-cutoff proof is in the companion note. These tests check
two groups: rational proof identities, and complete rational thermal
fixtures/tangent certificates with two independent full histories.
No physical transfer spectrum or interacting Haar integral is evaluated.
"""
from fractions import Fraction as F
from itertools import product
import hashlib
import json

import sympy as sp


def scalar_kernel(t, x):
    if x == 0:
        return F(0), F(0)
    if x == 1:
        return F(1), F(0)
    a = x**t / (1 - x**t + x**(2*t))
    d = x**(t-1)*(1-x*x)*(1-x**t) / (2*(1+x**(3*t)))
    return a, d


def tangent(t, x):
    a, d = scalar_kernel(t, x)
    a_prime = t*x**(t-1)*(1-x**(2*t))/(1-x**t+x**(2*t))**2
    d_prime = d * (F(t-1)/x - 2*x/(1-x*x)
                  - t*x**(t-1)/(1-x**t)
                  - 3*t*x**(3*t-1)/(1+x**(3*t)))
    h = d_prime/a_prime
    intercept = d-h*a
    assert intercept > 0
    return h, intercept


def symbolic_proof_group():
    a, z, x = sp.symbols("a z x", positive=True)
    rational = a*(1-a)/(z+a*(z*z+z+1))
    assert sp.cancel(sp.diff(rational, a, 2)
                     + 2*z*(z+1)**2/(z+a*(z*z+z+1))**3) == 0
    assert sp.cancel(rational-a*sp.diff(rational,a)
                     - a*a*(z+1)**2/(z+a*(z*z+z+1))**2) == 0
    # The positive inverse representation also independently confirms concavity.
    e = z*z+z+1
    inverse_form = -a/e+(z+e)/e**2-z*(z+e)/(e**2*(z+e*a))
    assert sp.cancel(rational-inverse_form) == 0
    for t in (2,12,13,14,15):
        first = x**t/(1-x**t+x**(2*t))
        assert sp.cancel(sp.diff(first,x)
                         - t*x**(t-1)*(1-x**(2*t))
                         /(1-x**t+x**(2*t))**2) == 0
        second = x**(t-1)*(1-x*x)*(1-x**t)/(2*(1+x**(3*t)))
        # Exact AM-GM supplier to the linear determinant exclusion.
        assert sp.cancel(second/(1-first)
                         - x**(t-1)/(2*sum(x**(2*k) for k in range(t)))) == 0
        # Direct derivative checks the rational tangent implementation independently.
        for point in (F(1,2),F(4,5),F(11,12)):
            h, intercept = tangent(t,point)
            s_point=sp.Rational(point.numerator,point.denominator)
            slope=sp.cancel(sp.diff(second,x)/sp.diff(first,x)).subs(x,s_point)
            assert slope == sp.Rational(h.numerator,h.denominator)
            assert second.subs(x,s_point)-slope*first.subs(x,s_point) == sp.Rational(intercept.numerator,intercept.denominator)
    return {
        "status":"PASS",
        "rational_integrand_second_derivative":"-2*z*(z+1)**2/(z+a*(z*z+z+1))**3",
        "positive_intercept_identity":"a**2*(z+1)**2/(z+a*(z*z+z+1))**2",
        "inverse_identity":True,
        "exact_tangent_derivatives":[2,12,13,14,15],
        "finite_am_gm_identity":True,
    }


def make_fixture(variant):
    # All listed states and all four outputs are retained. Within each
    # declared momentum, the four real source matrices are symmetric,
    # hence their summed squared entries have exact exchange symmetry.
    # This is only a norm-symmetric algebra fixture, not a Majorana model.
    eigenvalues=[F(1),F(4,5),F(4,5),F(3,5),F(0),F(1,2),F(1,3)]
    momenta=[0,0,0,0,0,1,1]
    if variant:
        eigenvalues=[F(1),F(5,6),F(5,6),F(2,3),F(0),F(3,4),F(1,4)]
    rows=[]
    for i,r in enumerate(eigenvalues):
        for j,s in enumerate(eigenvalues):
            if momenta[i] != momenta[j]:
                continue
            low,high=sorted((i,j))
            column=[F((low+1)*(k+2)+(high+2)*(variant+1), (k+1)*(high+2))
                    * (-1)**(low+high+k+variant) for k in range(4)]
            rows.append((i,j,r,s,sum(c*c for c in column)))
    return eigenvalues,momenta,rows


def thermal(rows,N,time,divisor):
    return sum(r**(N-time)*s**time*square
               for _,_,r,s,square in rows)/divisor


def direct_summary(fixture,N):
    eig,mom,rows=fixture
    t=N//3
    Z=sum(r**N for r in eig)
    divisor=N**3*Z
    Q=thermal(rows,N,0,divisor)
    before=thermal(rows,N,t-1,divisor)
    b=thermal(rows,N,t,divisor)
    after=thermal(rows,N,t+1,divisor)
    derivative=(before-after)/2
    assert 0 < b < Q
    assert derivative > 0
    folded_q=folded_b=folded_d=F(0)
    equal_weight=zero_weight=F(0)
    for i,j,r,s,square in rows:
        if i>j:
            continue
        if i==j:
            weight=r**N*square/divisor
            a,d=F(1),F(0)
        else:
            weight=(r**N+s**N)*square/divisor
            larger,smaller=max(r,s),min(r,s)
            if larger==0:
                a,d=F(1),F(0)
            else:
                a,d=scalar_kernel(t,smaller/larger)
        folded_q+=weight
        folded_b+=weight*a
        folded_d+=weight*d
        if r==s:
            equal_weight+=weight
        elif r==0 or s==0:
            zero_weight+=weight
    assert (folded_q,folded_b,folded_d)==(Q,b,derivative)
    assert equal_weight>0 and zero_weight>0
    return dict(Q=Q,b=b,D=derivative,before=before,after=after,
                divisor=divisor,Z=Z,rows=rows,equal_weight=equal_weight,
                zero_weight=zero_weight)


def thermal_tangent_group():
    ratios=[F(1,4),F(1,2),F(2,3),F(3,4),F(4,5),
            F(5,6),F(9,10),F(11,12),F(23,24),F(47,48)]
    sampled=[F(j,40) for j in range(41)]
    reports=[]
    for N in (36,39,42,45):
        t=N//3
        left=direct_summary(make_fixture(0),N)
        right=direct_summary(make_fixture(1),N)
        bounds=[]
        for x0 in ratios:
            h,k=tangent(t,x0)
            a0,d0=scalar_kernel(t,x0)
            assert d0==h*a0+k
            for x in sampled:
                a,d=scalar_kernel(t,x)
                assert d<=h*a+k
            for full in (left,right):
                assert full["D"]<=h*full["b"]+k*full["Q"]
                # Replacing the complete equal-time square by any upper
                # bound is valid regardless of the slope's sign.
                assert full["D"]<=h*full["b"]+k*(2*full["Q"])
            bounds.append((x0,h,k))
        assert any(h<0 for _,h,_ in bounds)
        assert any(h>0 for _,h,_ in bounds)

        # Both complete independent histories, all four arcs, all 16 output
        # products and each history's own original common momentum remain.
        tensor_rows=[]
        for (i,j,r,s,w),(k,l,u,v,z) in product(left["rows"],right["rows"]):
            tensor_rows.append(((i,k),(j,l),r*u,s*v,w*z))
        tensor_divisor=left["divisor"]*right["divisor"]
        tensor_q=thermal(tensor_rows,N,0,tensor_divisor)
        tensor_b=thermal(tensor_rows,N,t,tensor_divisor)
        tensor_before=thermal(tensor_rows,N,t-1,tensor_divisor)
        tensor_after=thermal(tensor_rows,N,t+1,tensor_divisor)
        tensor_d=(tensor_before-tensor_after)/2
        assert tensor_q==left["Q"]*right["Q"]
        assert tensor_b==left["b"]*right["b"]
        assert tensor_before==left["before"]*right["before"]
        assert tensor_after==left["after"]*right["after"]
        assert tensor_d==(left["D"]*(right["before"]+right["after"])
                          +right["D"]*(left["before"]+left["after"]))/2
        for _,h,k in bounds:
            assert tensor_d<=h*tensor_b+k*tensor_q
        # Negative controls: a centered product rule cannot use central
        # values in place of the actual arithmetic neighboring means.
        assert tensor_d != left["D"]*right["b"]+left["b"]*right["D"]
        # A tangent with negative slope needs its retained positive intercept.
        negative_h=next(h for _,h,_ in bounds if h<0)
        assert left["D"] > negative_h*left["b"]

        # Exact two-state sharpness of the scalar comparison, not a claim
        # of sharpness in the narrower factorized two-history source class.
        for x0 in ratios:
            two_rows=[(0,1,F(1),x0,F(30)),(1,0,x0,F(1),F(30))]
            div=N**3*(1+x0**N)
            b=thermal(two_rows,N,t,div)
            Q=thermal(two_rows,N,0,div)
            D=(thermal(two_rows,N,t-1,div)-thermal(two_rows,N,t+1,div))/2
            a0,d0=scalar_kernel(t,x0)
            h,k=tangent(t,x0)
            assert (b/Q,D/Q)==(a0,d0)
            assert D==h*b+k*Q

        report={
            "N":N,"t":t,
            "states_per_history":7,
            "complete_ordered_rows_per_history":len(left["rows"]),
            "spinor_outputs_per_history":4,
            "tensor_output_count":16,
            "complete_ordered_tensor_rows":len(tensor_rows),
            "equal_gap_retained":True,"zero_transfer_pairs_retained":True,
            "independent_histories":True,"rational_tangents":len(ratios),
            "rational_pair_samples":len(sampled),
            "Q":str(left["Q"]),"b":str(left["b"]),"negative_centered_derivative":str(left["D"]),
            "tensor_b":str(tensor_b),"tensor_negative_centered_derivative":str(tensor_d),
            "negative_controls_rejected":2,
        }
        # Compact digest binds all rational identities without huge output.
        raw=json.dumps(report,sort_keys=True,separators=(",",":")).encode()
        reports.append({k:v for k,v in report.items()
                        if k not in ("Q","b","negative_centered_derivative","tensor_b","tensor_negative_centered_derivative")})
        reports[-1]["complete_rational_values_sha256"]=hashlib.sha256(raw).hexdigest()
    return {"status":"PASS","complete_cutoff_fixtures":reports,
            "physical_spectrum_evaluated":False}


def main():
    groups=[symbolic_proof_group(),thermal_tangent_group()]
    print(json.dumps({
        "primary_groups":2,"status":"PASS",
        "groups":groups,
        "scope":"Exact finite rational identities and complete algebra fixtures; analytic uniformity is proved in the note; no physical Haar integral or score supplier is evaluated."
    },indent=2,sort_keys=True))


if __name__=="__main__":
    main()

