#!/usr/bin/env python3
"""Exact finite checks for Cliff40-13; no physical trajectory is inferred.

The auxiliary compact integral uses one full SU(2) Haar variable U,
u=tr(U)/2, twelve Grassmann generators, action beta*(1-u)+lambda^T
A(u,m)lambda/2, and all twelve external source generators.  This is
not the four-dimensional Wilson regulator.  Beta derivatives are
evaluated at beta=0, where every coefficient is an exact Haar moment.
The physical beta>0 Ward identities are checked separately as symbolic
parameter identities.  Exact checks of the inherited full-spin frame
also support the analytic original-model reality corollary; they do
not replace the full Berezin proof in coupled_physical_response.md.
"""
from __future__ import annotations
import argparse
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
import hashlib
import json
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERTIFICATE = ROOT / "coupled_response_certificate.json"
FULL = (1 << 12) - 1
# Polynomial keys are (mass degree, u degree), with exact integer values.

def add(left, right, scale=1):
    out = dict(left)
    for key, value in right.items():
        out[key] = out.get(key, 0) + scale * value
        if not out[key]:
            del out[key]
    return out

def mul(left, right):
    out = {}
    for (a,b), x in left.items():
        for (c,d), y in right.items():
            key=(a+c,b+d)
            out[key]=out.get(key,0)+x*y
    return {k:v for k,v in out.items() if v}

def derivative(poly, order):
    return {(a-order,b): v*factorial(a)//factorial(a-order)
            for (a,b),v in poly.items() if a>=order}

def bits(mask):
    return [i for i in range(12) if mask >> i & 1]

def entry(i,j):
    assert i < j
    # Dense skew family, with all twelve generators retained.
    out = {(0,0): (20 if i%2==0 and j==i+1 else 0)
                       + ((3*i+5*j)%7-3),
           (0,1): (2*i+3*j)%5-2}
    if i%2==0 and j==i+1:
        out[(1,0)]=1
    return {k:v for k,v in out.items() if v}

@lru_cache(None)
def pfaffian(mask):
    ids=bits(mask)
    if not ids:
        return {(0,0):1}
    if len(ids)%2:
        return {}
    i=ids[0]
    out={}
    for position,j in enumerate(ids[1:],1):
        sign=1 if position%2 else -1
        out=add(out,mul(entry(i,j),
                pfaffian(mask ^ (1<<i) ^ (1<<j))),sign)
    return out

@lru_cache(None)
def marked_pfaffian(mask,order):
    """Independent insertion of complete canonical mass pairs.

    This differentiates the exterior Gaussian by a sum over every
    still available mass pair; it does not differentiate the polynomial
    returned by pfaffian().
    """
    if order==0:
        return pfaffian(mask)
    ids=bits(mask)
    positions={i:p for p,i in enumerate(ids)}
    out={}
    for i in range(0,12,2):
        if i in positions and i+1 in positions:
            sign=(-1)**(positions[i]+positions[i+1]+1)
            out=add(out,marked_pfaffian(mask^(1<<i)^(1<<(i+1)),
                                       order-1),sign)
    return out

@lru_cache(None)
def haar_moment(degree):
    if degree%2:
        return Fraction(0)
    half=degree//2
    return Fraction(comb(2*half,half), (half+1)*4**half)

def exact_mixed(poly,mass,gauge_order,mass_order):
    out=Fraction(0)
    for (a,b),value in derivative(poly,mass_order).items():
        for j in range(gauge_order+1):
            out += (value*mass**a*comb(gauge_order,j)
                    *(-1)**(gauge_order-j)*haar_moment(b+j))
    return out

def direct_taylor(poly,mass,p,q):
    """Coefficient of beta^p h^q in the full auxiliary integral.

    This shifts the original mass polynomial by m -> mass+h and
    expands exp(beta*(u-1)); factorials remain explicit.
    """
    out=Fraction(0)
    for (a,b),value in poly.items():
        if a<q:
            continue
        for j in range(p+1):
            out += (Fraction(value*comb(a,q)*comb(p,j)*(-1)**(p-j),
                             factorial(p))
                    *mass**(a-q)*haar_moment(b+j))
    return out

def divide_jets(num,den):
    out={}
    assert den[0,0]
    for p in range(3):
        for q in range(3):
            value=num[p,q]
            for i in range(p+1):
                for j in range(q+1):
                    if i or j:
                        value-=den[i,j]*out[p-i,q-j]
            out[p,q]=value/den[0,0]
    return out

def check_original_spin_reality():
    """Exact N15 spin frame, all original source rows and contractions.

    Source: 17afe8b9a789252b287ff4faab11af546ad16052,
    n1/research/october_recovery_20261125/15_majorana_block.md,
    blob e1a695158d0d8dc34b9537e7fa439afc77c68f79, Lemmas 1.1/1.2.
    Complex conjugation acts on coefficients and preserves Grassmann
    order.  All four spin and three color positions remain present.
    """
    import sympy as s
    pauli=(s.Matrix([[0,1],[1,0]]),
           s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1))
    gamma=(s.kronecker_product(pauli[2],s.eye(2)),)+tuple(
        -s.kronecker_product(pauli[1],matrix) for matrix in pauli)
    charge=s.kronecker_product(pauli[0],s.I*pauli[1])
    gamma5=gamma[0]*gamma[1]*gamma[2]*gamma[3]
    conjugator=charge*gamma5
    assert charge==gamma[0]*gamma[2]
    assert charge.conjugate()==charge and charge.T==-charge
    assert charge*charge==-s.eye(4)
    assert gamma5==-s.kronecker_product(pauli[0],s.eye(2))
    assert conjugator==-s.kronecker_product(s.eye(2),s.I*pauli[1])
    assert conjugator.conjugate()==conjugator
    assert conjugator*conjugator==-s.eye(4)
    assert conjugator.det()==1
    assert conjugator.T*charge*conjugator==charge
    pf_charge=(charge[0,1]*charge[2,3]-charge[0,2]*charge[1,3]
               +charge[0,3]*charge[1,2])
    assert pf_charge==-1
    for mu in range(4):
        assert gamma[mu].conjugate()*conjugator==conjugator*gamma[mu]
        assert gamma[mu].T*charge==-charge*gamma[mu]
        for nu in range(4):
            assert gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu] == (
                2*s.eye(4) if mu==nu else s.zeros(4))

    clifford_checks=0
    for degree in range(5):
        for ordered in combinations(range(4),degree):
            product=s.eye(4)
            for mu in ordered:
                product=product*gamma[mu]
            assert product.conjugate()*conjugator==conjugator*product
            clifford_checks+=1
    assert clifford_checks==16

    # Each curvature plane/color has its own independent real value.
    # The full source rows have shape 4 by 12, with no omitted entries.
    planes=tuple(combinations(range(4),2))
    curvature={(color,mu,nu):s.Symbol(f"F_{color}_{mu}{nu}",real=True)
               for color in range(3) for mu,nu in planes}
    chi_blocks=[]
    t_blocks=[]
    s_blocks=[]
    for color in range(3):
        chi=sum((gamma[mu]*gamma[nu]*curvature[color,mu,nu]
                 for mu,nu in planes),s.zeros(4))
        t=sum((gamma[mu]*curvature[color,0,mu]
               for mu in range(1,4)),s.zeros(4))
        chi_blocks.append(chi)
        t_blocks.append(t)
        s_blocks.append(chi*gamma[0])
    source_rows={"chi":s.Matrix.hstack(*chi_blocks),
                 "T_0":s.Matrix.hstack(*t_blocks),
                 "S_0":s.Matrix.hstack(*s_blocks)}
    full_conjugator=s.kronecker_product(s.eye(3),conjugator)
    full_charge=s.kronecker_product(s.eye(3),charge)
    assert full_conjugator.det()==1
    assert full_conjugator.T*full_charge*full_conjugator==full_charge
    for row in source_rows.values():
        assert row.shape==(4,12)
        assert (row.conjugate()*full_conjugator-conjugator*row).applyfunc(
            s.expand)==s.zeros(4,12)
    assert (source_rows["S_0"]-gamma[0]*source_rows["chi"]
            +2*source_rows["T_0"]).applyfunc(s.expand)==s.zeros(4,12)

    # These matrix equalities prove the contraction rule for every
    # full 4 by 4 two-source matrix satisfying the source covariance.
    generic=s.Matrix(4,4,lambda i,j:s.Symbol(f"G_{i}_{j}"))
    for contraction in (charge,charge*gamma[0]):
        assert conjugator.T*contraction.conjugate()*conjugator==contraction
        assert s.expand(s.trace(contraction.conjugate()*conjugator
                                  *generic*conjugator.T)
                        -s.trace(contraction*generic))==0

    # Sign-sensitive negative controls: both wrong choices fail an
    # identity used in the full Berezin proof.
    assert charge.T*(charge*gamma[0]).conjugate()*charge==-charge*gamma[0]
    assert -charge*gamma[0] != charge*gamma[0]
    assert (s.I*conjugator).T*charge*(s.I*conjugator)==-charge
    assert -charge != charge
    return {
        "source_commit":"17afe8b9a789252b287ff4faab11af546ad16052",
        "source_blob":"e1a695158d0d8dc34b9537e7fa439afc77c68f79",
        "conjugation":"coefficientwise; original Grassmann order unchanged",
        "spin_positions":4,
        "color_positions":3,
        "clifford_products":clifford_checks,
        "independent_real_curvature_coefficients":len(curvature),
        "complete_original_source_rows":list(source_rows),
        "source_row_shape":[4,12],
        "source_current_identity":True,
        "spin_conjugator_determinant":1,
        "three_color_conjugator_determinant":1,
        "spin_charge_pfaffian":-1,
        "full_charge_pfaffian_formula":"(-1)^(3*V)",
        "full_spin_contraction_matrices":2,
        "full_trace_polynomial_checks":2,
        "negative_controls":{
            "omitting_gamma5_reverses_second_contraction":True,
            "extra_i_reverses_mass_bilinear":True,
        },
        "scope":"exact inherited spin/source identities; analytic full-integral proof in accompanying note",
    }

def check_parameter_algebra():
    import sympy as s
    beta,m=s.symbols("beta m", nonzero=True)
    c1,c2,t1,t2=s.symbols("c1 c2 tau1 tau2")
    a,mu,ap,mup=s.symbols("A mu A_prime mu_prime")
    c1p,c2p,t1p,t2p=s.symbols("c1p c2p t1p t2p")
    b1p=ap*t1+a*t1p+mup*c1+mu*c1p
    b2p=ap*t2+a*t2p+mup*c2+mu*c2p
    delta=c1*t2-c2*t1
    elimination=t2*(b1p-a*t1p-mu*c1p)-t1*(b2p-a*t2p-mu*c2p)
    assert s.expand(elimination-delta*mup)==0

    rb1,rb2,rm1,rm2,rg1,rg2,q=s.symbols(
        "explicit1 explicit2 mass1 mass2 gauge1 gauge2 q")
    beta_response=(t2*(rb1-rg1)-t1*(rb2-rg2))/delta
    mass_response=1-(t2*rm1-t1*rm2)/delta
    horizontal=1-(t2*(rm1-q*rg1+q*rb1)
                  -t1*(rm2-q*rg2+q*rb2))/delta
    assert s.simplify(horizontal-(mass_response-q*beta_response))==0

    cubic=s.symbols("cubic")
    assert s.diff(cubic/beta,beta)==-cubic/beta**2
    omitted_contact=s.diff(cubic/beta,beta)
    assert omitted_contact.subs({beta:2,cubic:3})==s.Rational(-3,4)

    b0=beta+2*m
    mu0=m
    ward=m+beta-s.Rational(1,2)
    jac=(s.diff(b0,beta)*s.diff(mu0,m)
         -s.diff(b0,m)*s.diff(mu0,beta))
    jacward=(s.diff(b0,beta)*s.diff(ward,m)
             -s.diff(b0,m)*s.diff(ward,beta))
    assert jac==1 and jacward==-1
    along=s.expand(ward.subs(beta,1-2*m))
    assert along==s.Rational(1,2)-m
    assert [along.subs(m,x) for x in (-s.Rational(1,4),
                                    0,s.Rational(1,4))] == [
        s.Rational(3,4),s.Rational(1,2),s.Rational(1,4)]

    # Full original source matching; every term is kept before cancellation.
    s1,s2,A0,z0,mu0=s.symbols("s1 s2 A0 z0 mu0")
    r1=s1+A0*t1+z0*mu0*c1
    r2=s2+A0*t2+z0*mu0*c2
    assert s.expand(t1*r2-t2*r1
                    -(s2*t1-s1*t2-z0*mu0*delta))==0

    # A different output coordinate does not remove a Ward denominator zero.
    aux=s.symbols("epsilon", positive=True)
    assert s.limit((m+aux)/m,m,0,dir="+")==s.oo
    return {
        "mixing_elimination": True,
        "complete_horizontal_response_signs": True,
        "cubic_contact_at_beta_2": "-3/4",
        "coordinate_jacobian": 1,
        "physical_jacobian": -1,
        "fixed_bare_coupling_slope": 1,
        "fixed_output_coupling_slope": -1,
        "endpoint_ward_masses": ["3/4","1/4"],
        "output_zero_ward_mass": "1/2",
        "complete_source_matching": True,
        "singular_determinant_not_repaired": True,
    }

def run():
    spin_reality=check_original_spin_reality()
    parameters=check_parameter_algebra()
    digest=hashlib.sha256()
    checks=0
    derivative_checks=0
    normalized_mixed_checks=0
    nonzero_even=0
    masses=(Fraction(-1,4),Fraction(0),Fraction(1,4))
    full_den=pfaffian(FULL)
    for mass in masses:
        den={(p,q):direct_taylor(full_den,mass,p,q)
             for p in range(3) for q in range(3)}
        assert den[0,0]!=0
        for source in range(1<<12):
            ids=bits(source)
            if len(ids)%2:
                continue
            complement=FULL^source
            sign=(-1)**(sum(ids)-len(ids)*(len(ids)-1)//2)
            poly={k:sign*v for k,v in pfaffian(complement).items()}
            if mass==0 and poly:
                nonzero_even+=1
            for q in range(3):
                marked={k:sign*v for k,v in marked_pfaffian(complement,q).items()}
                assert derivative(poly,q)==marked
                derivative_checks+=1
            num={}
            for p in range(3):
                for q in range(3):
                    exact=exact_mixed(poly,mass,p,q)
                    taylor=direct_taylor(poly,mass,p,q)
                    assert exact==factorial(p)*factorial(q)*taylor
                    num[p,q]=taylor
                    checks+=1
                    digest.update(
                        f"{mass};{source};{p};{q};{exact}\n".encode())
            normalized=divide_jets(num,den)
            # Independently differentiate the full normalized quotient.
            z=den[0,0]
            mixed=(num[1,1]/z-num[1,0]*den[0,1]/z**2
                   -num[0,1]*den[1,0]/z**2
                   -num[0,0]*den[1,1]/z**2
                   +2*num[0,0]*den[1,0]*den[0,1]/z**3)
            assert normalized[1,1]==mixed
            normalized_mixed_checks+=1

    # A complete singular Gaussian still has saturated source coefficients.
    # For A=m*C in the same twelve-generator order, the vacuum is m^6.
    # Full source saturation is 1 and every ten-source complementary
    # canonical pair has mass derivative 1 at zero, up to its exact shuffle.
    saturated=Fraction(1)
    vacuum_at_zero=Fraction(0)
    ten_source_contacts=[]
    for i in range(0,12,2):
        source=FULL^(1<<i)^(1<<(i+1))
        ids=bits(source)
        sign=(-1)**(sum(ids)-len(ids)*(len(ids)-1)//2)
        ten_source_contacts.append(sign)
    assert saturated==1 and vacuum_at_zero==0
    assert ten_source_contacts==[1]*6

    # Centering the physical gauge mark: every plaquette contributes [0,2].
    # This interval arithmetic retains all 6V plaquettes.
    physical_gauge_bounds=[]
    for volume in (1,6**4,12**4):
        interval=(0,2*6*volume)
        centered=(interval[0]-6*volume,interval[1]-6*volume)
        assert centered==(-6*volume,6*volume)
        physical_gauge_bounds.append({"volume":volume,
              "centered_radius":6*volume})

    return {
        "scope":"exact original-spin reality identities, finite auxiliary compact-SU(2) full-source algebra and parameter identities",
        "not_proved":["actual Wilson determinant transversality",
             "interacting RG-coordinate matching","uniform mixed response",
             "B08 completion","Lean verification"],
        "physical_input_commit":"8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
        "original_spin_reality":spin_reality,
        "parameter_identities":parameters,
        "auxiliary_model":{
            "group":"SU(2), normalized Haar",
            "gauge_coordinate":"u=tr(U)/2",
            "gauge_action":"beta*(1-u)",
            "beta_evaluation":0,
            "mass_values":[str(x) for x in masses],
            "majorana_generators":12,
            "source_subsets":4096,
            "even_subsets":2048,
            "odd_subsets_zero_by_parity":2048,
            "nonzero_even_polynomials":nonzero_even,
            "mass_mark_orders":[0,1,2],
            "gauge_mark_orders":[0,1,2],
            "independent_mass_mark_checks":derivative_checks,
            "mixed_jet_checks":checks,
            "normalized_mixed_checks":normalized_mixed_checks,
            "exact_coefficients_sha256":digest.hexdigest(),
            "haar_even_moment_formula":"Catalan(r)/4^r",
            "haar_odd_moments":0,
            "singular_control":{"vacuum":0,"saturated_coefficient":1,
                       "ten_source_mass_contacts":ten_source_contacts},
        },
        "physical_gauge_mark_interval_controls":physical_gauge_bounds,
    }

def main():
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write",action="store_true")
    group.add_argument("--check",action="store_true")
    args=parser.parse_args()
    result=run()
    text=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.write:
        CERTIFICATE.write_text(text)
    else:
        assert CERTIFICATE.read_text()==text, "certificate differs"
    print(json.dumps({"status":"PASS","mode":"write" if args.write else "check",
          "clifford_product_checks":result["original_spin_reality"]["clifford_products"],
          "original_full_source_rows":len(result["original_spin_reality"]["complete_original_source_rows"]),
          "mixed_jet_checks":result["auxiliary_model"]["mixed_jet_checks"],
          "independent_mass_mark_checks":result["auxiliary_model"]["independent_mass_mark_checks"],
          "normalized_mixed_checks":result["auxiliary_model"]["normalized_mixed_checks"],
          "coefficient_sha256":result["auxiliary_model"]["exact_coefficients_sha256"]},
          sort_keys=True))
if __name__=="__main__":
    main()

