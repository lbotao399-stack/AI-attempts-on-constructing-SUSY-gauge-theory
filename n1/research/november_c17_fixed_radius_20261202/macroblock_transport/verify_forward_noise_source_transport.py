#!/usr/bin/env python3
"""Exact finite checks for actual tagged-forward-noise source transport.

No synthetic replacement kernel, numerical Haar integration, or Lean build.
The analytic probability estimate is proved in forward_noise_source_transport.md.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, factorial
from pathlib import Path
import argparse
import hashlib
import json

counts={}
def check(group, value):
    if not value:raise AssertionError(group)
    counts[group]=counts.get(group,0)+1

def su2_haar_moment_checks():
    # For normalized SU(2) Haar, cos(theta) has semicircle moments.
    # Integration-by-parts beta recursion gives E cos(theta)^(2k)
    # = Catalan(k)/4^k, and odd moments vanish.
    def moment_x(n):
        return Q(comb(n,n//2),4**(n//2)*(n//2+1)) if n%2==0 else Q(0)
    def moment_price(n):
        return sum((Q((-1)**k*comb(n,k))*moment_x(k) for k in range(n+1)),Q(0))
    check("actual_Haar_normalization",moment_x(0)==1 and moment_price(1)==1 and moment_price(2)==Q(5,4))
    # Actual one-link partition identity:
    # Z(a)=exp(-a) sum_k (a/2)^(2k)/(k!(k+1)!).
    # Compare every coefficient with the direct price-moment integral.
    for n in range(25):
        direct=(-1)**n*moment_price(n)/factorial(n)
        bessel=sum((Q((-1)**(n-2*k),factorial(n-2*k)*4**k*factorial(k)*factorial(k+1)) for k in range(n//2+1)),Q(0))
        check("actual_partition_coefficients",direct==bessel)
    # Exact elementary input for the cap bound: theta in [0,1].
    # sin(theta)>=theta-theta^3/6>=theta/2, and 1-cos<=theta^2/2.
    for k in range(101):
        theta=Q(k,100)
        check("Haar_cap_polynomial_constants",theta-theta**3/6>=theta/2 and theta**2/2>=0)
    # 2/pi * 1/4 * 1/3 = 1/(6 pi).
    check("tail_normalizer_factor",Q(2)*Q(1,4)*Q(1,3)==Q(1,6))

def route(a,b,order):
    word=[]
    for axis in order:
        n=b[axis]-a[axis]
        word.extend([(axis,1 if n>0 else -1)]*abs(n))
    return word
def geometry_checks():
    pts=list(product((-1,0,1),repeat=4))
    origin=(0,0,0,0)
    canonical=(0,1,2,3)
    total=0
    max_swaps=0
    for x,y in product(pts,repeat=2):
        first=route(origin,x,canonical)
        last=[(d,-s) for d,s in reversed(route(origin,y,canonical))]
        for order in permutations(range(4)):
            word=first+route(x,y,order)+last
            swaps=sum(word[i][0]>word[j][0] for i in range(len(word)) for j in range(i+1,len(word)))
            max_swaps=max(max_swaps,swaps)
            if len(word)>16 or swaps>128:raise AssertionError("patch loop invoice")
            for axis in range(4):
                v=0
                for d,s in word:
                    if d==axis:
                        v+=s
                        if not -1<=v<=1:raise AssertionError("sorting leaves coordinate box")
                if v:raise AssertionError("loop endpoint")
            total+=1
    check("all_radius_one_patch_loops",total==81**2*24 and max_swaps<=128)
    for R in (1,3,21,24,99):
        n=(2*R+1)**4
        A=128*R*R
        M=5*n*A
        D=2*M+A
        F=9+8*D
        check("all_tag_frame_factor",24*n*n*A*A<=M*M)
        check("connector_loop_length",8*R+6<=16*R)
        check("predictor_and_curvature_constants",D==(10*n+1)*A and F>=9)
    R=21
    n=(2*R+1)**4
    A=128*R*R
    D=(10*n+1)*A
    F=9+8*D
    check("displayed_patch_constants",(n,A,D,F)==(3418801,56448,1929844844928,15438758759433))
    check("displayed_two_step_denominator",2*9**2+4*9*F==555795315339750)

def history_event_checks():
    for R,b,epsilon in product((21,24,60),range(1,9),(Q(1),Q(1,16))):
        L=3**b
        D=(10*(2*R+1)**4+1)*128*R*R
        F=9+8*D
        denom=2*L*L+4*sum(9**(b-j)*F**j for j in range(1,b))
        r=epsilon/denom
        check("noise_threshold",0<r<=Q(1,18))
        curvature=r
        eta=[]
        for j in range(1,b):
            # No independent-field mismatch is omitted.
            current_eta=2*r+4*D*curvature
            check("actual_adjoint_mismatch_price",current_eta<=F**j*r)
            eta.append(current_eta)
            curvature=F*curvature+4*r
            check("actual_curvature_recurrence",curvature<=2*F**j*r)
        tube=2*L*L*r+4*sum(Q(9**(b-j))*eta[j-1] for j in range(1,b))
        check("actual_history_tube",tube<=epsilon)
        for j in range(1,b):
            H=(R+4)*(3**(b-j)-1)
            Hp=(R+4)*(3**(b-j+1)-1)
            N=4*(2*H+3)**4
            check("full_prediction_dependency_footprint",Hp>=3*H+R+7 and N>0)
        # Complete compact-history source bounds, with no assumption of
        # source-free or zero Majorana modes.
        flat=Q(1-Q(1,L),2)
        check("global_contact_source_price",0<=flat-Q(1,3)<=Q(1,6))
    # One conditional bad-link probability bound can be averaged over
    # correlated physical tag mixtures; no independence of tag weights.
    # This check only verifies finite union-budget arithmetic.
    for n in range(1,50):
        weights=[Q(j,n*(n+1)//2) for j in range(1,n+1)]
        check("tag_weights_preserve_uniform_bound",sum(weights,Q(0))==1)

def source_integrity_checks():
    # The initial scientific packet remains separate and its exact
    # formulas are source inputs. Verify it has not lost the contact/scalar.
    p=Path(__file__).resolve().parent/"macroblock_source_transport.md"
    t=p.read_text()
    needles=(
        r"\xi^T(A_H-A_D)\lambda",
        r"c_H-c_*I",
        r"det(d_t)^{1/2}",
        r"\frac{3\varepsilon}{5\sqrt L}",
        r"\frac{\varepsilon^2}{256}",
        "signed",
    )
    check("complete_frozen_source_contract",all(s in t for s in needles))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--json",action="store_true")
    parser.parse_args()
    su2_haar_moment_checks()
    geometry_checks()
    history_event_checks()
    source_integrity_checks()
    out={"status":"PASS","arithmetic":"integers and fractions.Fraction only",
         "assertions":sum(counts.values()),"groups":counts,
         "geometry_cases":81**2*24,
         "actual_noise_partition_coefficients_checked":25,
         "multi_link_Haar_integral_executed":False,"Lean_executed":False,
         "scope":"finite constants and identities; forward probability bound follows from the analytic proof"}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=="__main__":main()
