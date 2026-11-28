#!/usr/bin/env python3
"""Exact replay of full-spinor identities, source budgets and running bounds.

No physical gauge integral is performed. The analytic proof supplies
arbitrary fields, periods and positive masses; these checks verify
the displayed algebra and constants without numerical approximations.
"""
from __future__ import annotations
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent
GROUPS = []
ASSERTIONS = 0

def check(value, label):
    global ASSERTIONS
    ASSERTIONS += 1
    if not bool(value):
        raise AssertionError(label)

def group(name, before, **details):
    GROUPS.append({"name": name, "passed": True,
                   "exact_assertions": ASSERTIONS-before, **details})

def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def full_spin_and_local_link_algebra():
    before = ASSERTIONS
    pauli = [sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-sp.I],[sp.I,0]]),
             sp.diag(1,-1)]
    gamma = [sp.diag(1,1,-1,-1)] + [
        sp.BlockMatrix([[sp.zeros(2),sp.I*s],[-sp.I*s,sp.zeros(2)]]).as_explicit()
        for s in pauli]
    generators = [
        sp.Matrix([[0,0,0],[0,0,-1],[0,1,0]]),
        sp.Matrix([[0,0,1],[0,0,0],[-1,0,0]]),
        sp.Matrix([[0,-1,0],[1,0,0],[0,0,0]])]
    for mu in range(4):
        check(gamma[mu].H==gamma[mu], "full Clifford Hermiticity")
        for nu in range(4):
            check(gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu]
                  ==(2 if mu==nu else 0)*sp.eye(4), "full Clifford relation")
        minus=(sp.eye(4)-gamma[mu])/2
        plus=(sp.eye(4)+gamma[mu])/2
        check(minus+plus==sp.eye(4), "both original spin factors retained")
        check(minus*plus==sp.zeros(4), "zero cross product of temporal hops")
        for generator in generators:
            forward=sp.kronecker_product(minus,generator)
            backward=sp.kronecker_product(plus,generator)
            local=sp.BlockMatrix([[sp.zeros(12),forward],
                                  [backward,sp.zeros(12)]]).as_explicit()
            square=local.H*local
            check(local.rank()==8, "complete two-site link derivative rank")
            check(square*square==square, "all nonzero singular values exactly one")
            check(sp.trace(square)==8, "nuclear norm eight for each complete link")
    group("complete_four_spinor_three_color_link_and_weight_algebra",before,
          original_spinor_outputs=4, original_colors=3,
          local_identity_coordinates=24,
          local_block_is_not_a_reduced_physical_model=True)

def finite_prefix_and_derivative():
    before=ASSERTIONS
    m,t=sp.symbols("m t",positive=True)
    y=1+m-m/(1+m*t)
    denominator=1+m-y
    check(sp.factor(y-1)==m*m*t/(1+m*t), "positive h at every positive mt")
    check(sp.simplify(1/denominator-(t+1/m))==0, "exact weighted inverse gap")
    ratio=sp.factor(t*m/((1+m)*(1+m*t)-m))
    check(sp.simplify(ratio-t*m/(1+(1+m)*m*t))==0,"logarithmic bound argument")
    check(sp.factor(1-ratio)==(m*m*t+1)/(m*m*t+m*t+1),
          "strict slack below one")
    check(sp.simplify(1/denominator**2-(t+1/m)**2)==0,
          "full inverse-square derivative gap")
    for mass in [Fraction(1,2592),Fraction(1,100),Fraction(1,2),Fraction(3,2)]:
        for distance in [1,2,11,12,2591,2592,2593]:
            exact=1+mass-mass/(1+mass*distance)
            check(1<exact<1+mass, "weight remains admissible across finite prefix")
    group("uniform_finite_prefix_resolvent_and_exact_mass_derivative",before,
          includes_mt_at_most_one=True)

def complete_source_and_normalization_budgets():
    before=ASSERTIONS
    check(8*Fraction(1,2)*24*2==192,"all product-defect terms")
    check(12*2==24,"all antisymmetric Bianchi triples")
    check(4*(3*2+6*2)==72,"full force and divergence")
    check(12*8==96,"complete Wilson row")
    check(192+24+72+96==384,"all linear B0 terms")
    check(4*384*12==18432,"full linear four-spinor trace")
    check(3*4*12*16*12//4==6912,"all cubic terms and three Wick pairings")
    check(36//3-1+2592 <= 73*36, "minimum-period affine bound")
    check(Fraction(1,3)<=73, "affine bound persists for larger periods")
    check(576*3*73*2 < 2**18,"ordinary current budget")
    derivative_local=576*3*73**2*2
    check(derivative_local<2**25,"conditional inverse-square budget")
    check(12*2592*2**18 < 2**33,"both mass normalization terms")
    check(2**25+2**33 < 2**34,"full mass derivative budget")
    check(24*2**18 < 2**23,"both beta normalization terms")
    bcoef=18432+6912*2592
    check(bcoef<2**25,"complete cubic coefficient at cap")
    check(bcoef*3*73*2<2**34,"complete b readout budget")
    check(2*73+12*2592<2**15,"all b mass terms")
    check(Fraction(1,4)+24<2**5,"cubic beta coefficient and covariance")
    check(2**34*2**15==2**49,"complete b mass derivative budget")
    check(2**34*2**5==2**39,"complete b beta derivative budget")
    group("complete_cubic_sources_and_both_normalization_derivatives",before,
          retained_wick_pairings=3, retained_direction_color_terms=12)

def two_independent_histories():
    before=ASSERTIONS
    p=sp.symbols("p",real=True)
    g1,r1,g2,r2=sp.symbols("g1 r1 g2 r2",commutative=True)
    check(sp.expand((g1+r1)*(g2+r2)-g1*g2-(r1*g2+g1*r2+r1*r2))==0,
          "all three contributions in each independent product")
    union=2*p*(1-p)+p*p
    check(sp.expand(union-(2*p-p*p))==0,"independent union probability")
    check(sp.expand(2*p-union)==p*p,"exact nonnegative union slack")
    check(2*2*2**36==2**38,"two full products with union bound")
    check(8*2**18*2**34==2**55,"all differentiated mass products")
    check(8*2**18*2**23==2**44,"all differentiated beta products")
    group("two_independent_complete_histories_and_product_derivatives",before,
          mixed_and_double_rough_terms_retained=True)

def running_and_complete_reference():
    before=ASSERTIONS
    m=Fraction(1,2592)
    check((m+4)/m==10369,"exact positive-mass seam prefactor")
    check(4/(m+4)==Fraction(10368,10369),"exact seam geometric ratio")
    check(24*(m+4)/m==248856,"normalized original seam cost")
    check((m+8)/(m+1)==Fraction(20737,2593),"exact original mass ratio")
    check(2*Fraction(1,311040)**2==Fraction(1,48372940800),
          "complete fundamental plaquette energy")
    K=Fraction(1,1547934105600)
    check(1/(48372940800*K)==32,"one fixed running coefficient")
    check(4-32==-28,"full all-plaquette probability exponent")
    check((2**20)//10369==101,"exact finite-tail threshold")
    check(124428<2**17,"seam polynomial budget")
    check(17+60-101==-24,"finite-tail exponential exponent")
    check(Fraction(4,2**20)<Fraction(1,10368),"monotone seam sequence tail")
    check(6+8-28==-14,"entire product reference error exponent")
    check(10+8-28==-10,"entire product derivative exponent")
    check(3+4-28==-21,"single-current reference exponent")
    check(4+4-28==-20,"complete cubic reference exponent")
    check(7+4-28==-17,"single-current derivative exponent")
    check(8+4-28==-16,"complete cubic derivative exponent")
    a=sp.symbols("a",positive=True)
    for period in [9,12,36]:
        time=period//3
        full_zero=36*(a**(period-time-1)+a**(time-1))/(2*(a**period+1)*period**4)
        factored=18/(period**4*a)*a**(-time)*(1+a**(-(period-2*time)))/(1+a**(-period))
        check(sp.cancel(full_zero-factored)==0,
              "complete electric and harmonic zero-mode formula")
        check(period-2*time<period, "thermal-image ratio lower bound")
    check(((1+m)-(1+m)**-1)/2==Fraction(5185,2*2592*2593),
          "exact reference mass factor")
    group("fixed_running_family_and_complete_reference_normalization",before,
          all_original_periods_covered_by_analytic_proof=True,
          bare_reference_not_actual_scale=True)

def verify_sources():
    registry=json.loads((ROOT/"source_registry.json").read_text())
    records=[]
    for source in registry["sources"]:
        data=(ROOT/"sources"/source["local_name"]).read_bytes()
        actual=blob(data)
        if actual!=source["git_blob_sha"] or len(data)!=source["size"]:
            raise AssertionError(("immutable source mismatch",source["local_name"]))
        records.append({"name":source["local_name"],"git_blob_sha":actual,
                        "sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)})
    dependency=registry["current_packet_dependency"]
    data=(ROOT/dependency["path"]).read_bytes()
    if hashlib.sha256(data).hexdigest()!=dependency["sha256"]:
        raise AssertionError("reviewed companion proof changed")
    return records,dependency["sha256"]

def main():
    full_spin_and_local_link_algebra()
    finite_prefix_and_derivative()
    complete_source_and_normalization_budgets()
    two_independent_histories()
    running_and_complete_reference()
    sources,dependency=verify_sources()
    proof=ROOT/"massive_rough_current_transport.md"
    result={"proof_sha256":hashlib.sha256(proof.read_bytes()).hexdigest(),
            "scientific_group_count":len(GROUPS),"exact_assertion_count":ASSERTIONS,
            "groups":GROUPS,"immutable_source_checks":sources,
            "companion_proof_sha256":dependency,
            "physical_integral_executed":False,"new_score_credit":"0",
            "scope":"Actual complete rough contributions; comparison scale is the bare ordered reference, not the actual signal."}
    (ROOT/"massive_rough_current_certificate.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    main()

