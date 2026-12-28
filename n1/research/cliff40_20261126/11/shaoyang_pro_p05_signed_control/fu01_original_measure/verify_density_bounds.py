#!/usr/bin/env python3
"""NEW exact original-link density/heatbath certificates; no old box replay."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial, isqrt, comb
from functools import lru_cache
import ast
import hashlib
import importlib.util
import json

packet = Path(__file__).resolve().parent
old = packet.parent
root = next(p for p in packet.parents if (p / ".git").exists())
helper_path = old / "verify_spin_trace.py"
spec = importlib.util.spec_from_file_location("p05_matrix_definitions", helper_path)
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)  # imports definitions; main() is never called

def div(a,b):
    den=b[0]*b[0]+b[1]*b[1]
    assert den
    z=g.mul(a,g.conj(b))
    return z[0]/den,z[1]/den

def rank(a):
    a=[list(r) for r in a]; row=0
    for col in range(len(a[0])):
        p=next((i for i in range(row,len(a)) if a[i][col]!=g.Z),None)
        if p is None: continue
        a[row],a[p]=a[p],a[row]
        pivot=a[row][col]
        a[row]=[div(x,pivot) for x in a[row]]
        for i in range(row+1,len(a)):
            z=a[i][col]
            if z!=g.Z:
                a[i]=[g.add(x,g.neg(g.mul(z,y))) for x,y in zip(a[i],a[row])]
        row+=1
        if row==len(a): break
    return row

def stereo(v):
    v=tuple(map(F,v)); h=sum(x*x for x in v)
    return ((1-h)/(1+h),*(2*x/(1+h) for x in v))

def endpoint_update(rot, base, mu, seam=1):
    dr=g.ma(rot,g.ms(base,g.q(-1)))
    pm=g.ms(g.ma(g.E4,g.ms(g.gamma[mu],g.q(-1))),g.q(F(1,2)))
    pp=g.ms(g.ma(g.E4,g.gamma[mu]),g.q(F(1,2)))
    f=g.ms(g.kron(pm,dr),g.q(-seam))
    b=g.ms(g.kron(pp,g.trans(dr)),g.q(-seam))
    d=g.blocks(g.zeros(12),f,b,g.zeros(12))
    cc=g.blocks(g.C12,g.zeros(12),g.zeros(12),g.C12)
    a=g.mm(cc,d)
    assert g.trans(a)==g.ms(a,g.q(-1))
    ff=[row[12:] for row in a[:12]]
    assert rank(ff)<=4 and rank(a)<=8
    gram=g.mm(g.dag(dr),dr)
    tr=sum(gram[i][i][0] for i in range(3))
    sigma2=tr/2
    assert F(0)<=sigma2<=4 and rank(dr)<=2
    assert g.mm(gram,gram)==g.ms(gram,g.q(sigma2))
    return rank(a)

quats=[stereo(x) for x in [(0,0,0),(1,0,0),(0,1,0),(0,0,1),
                         (F(1,3),F(1,2),0),(1,1,1),
                         (F(2,5),F(-3,7),F(1,11))]]
rank_checks=0
for mu in range(4):
    for quat in quats:
        rot=g.adj(quat)
        assert g.mm(g.trans(rot),rot)==g.E3
        for seam in (-1,1):
            endpoint_update(rot,g.E3,mu,seam)
            rank_checks+=1

# Read only immutable coordinate data; do not execute the original sign script.
witness_path=root/"n1/research/stage45_wilson_homogeneous_sign_20261128/verify_homogeneous_sign.py"
tree=ast.parse(witness_path.read_text())
data=next(ast.literal_eval(n.value) for n in tree.body
          if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="DATA" for t in n.targets))
witness=[stereo([F(x,10**15) for x in xyz]) for xyz in data]
for mu in range(4):
    for seam in (-1,1):
        endpoint_update(g.E3,g.adj(witness[mu]),mu,seam)
        rank_checks+=1
assert rank_checks==64

# The rank-eight statement is on compact links; a nonunit quaternion is rejected.
bad=g.adj((F(2),F(0),F(0),F(0)))
dr=g.ma(bad,g.ms(g.E3,g.q(-1)))
assert rank(dr)==3

def haar(alpha):
    if any(n%2 for n in alpha): return F(0)
    m=[n//2 for n in alpha]; total=sum(m)
    numerator=F(1)
    for n in m:
        numerator*=F(factorial(2*n),4**n*factorial(n))
    return numerator/factorial(total+1)

# Actual spin-one SU(2) characters; all identities are exact Haar integrals.
character_moments=[]
for k in range(1,5):
    value=sum(F(comb(k,j)*4**j*(-1)**(k-j))*haar((2*j,0,0,0)) for j in range(k+1))
    character_moments.append(value)
assert character_moments==[F(0),F(1),F(1),F(3)]
haar_checks=0
for n in range(9):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                alpha=(a,b,c,n-a-b-c)
                # Sphere relation is exact at every tested monomial.
                assert sum(haar(tuple(x+2*(i==j) for i,x in enumerate(alpha))) for j in range(4))==haar(alpha)
                haar_checks+=1

# Certified elementary constants used in the heatbath density maximum.
x=F(1,2); degree=8
partial=sum(x**n/F(factorial(n)) for n in range(degree+1))
remainder=x**(degree+1)/F(factorial(degree+1))/(1-x/F(degree+2))
assert partial+remainder<F(5,3)
assert F(3)*F(22,7)**3*F(5,3)/8<20
assert F(16,9)<2  # pi>3 gives the cap constant
assert sum(F(7)**n/factorial(n) for n in range(12))>432  # log432<7

N=432; V=N**4; t0=F(9820671690445,10**17); cap=F(1,2592)
eps=F(9,3200000000000000)
d=F(3240)*13**3*eps**3
assert d<F(1,10**36)
cost_witness=(12*V*t0+24)/(1-t0)
cost_window=(12*V*cap+24)/(1-cap)
assert cost_witness<42000000
assert cost_window<162000000
power=36*4*V
assert power==5015306502144
assert power-162000000>5000000000000
q0=F(3,4)+1/(V*t0+4)
K0=(1+2*q0)**4
assert q0<=1 and K0<=81
rho_best=F(21,29)
assert 2*rho_best==F(42,29)>1
assert F(2)*(9-1)/(9+1)==F(8,5)>1

# NEW moment evaluation at the old negative field's actual staple exterior.
# Homogeneous forward/backward staples for the temporal link (mu=0).
mu=0; h=[F(0)]*4
for nu in range(4):
    if nu==mu: continue
    a=g.qp(g.qp(witness[nu],g.qi(witness[mu])),g.qi(witness[nu]))
    b=g.qp(g.qp(g.qi(witness[nu]),g.qi(witness[mu])),witness[nu])
    h=[x+y+z for x,y,z in zip(h,a,b)]
norm2=sum(x*x for x in h)
assert 0<norm2<=36

def sqrt_bracket(v,scale=10**14):
    n=isqrt(v.numerator*scale*scale//v.denominator)
    return F(n,scale),F(n+1,scale)
def log_from_atanh(z,n=40):
    lo=2*sum(z**(2*j+1)/F(2*j+1) for j in range(n))
    hi=lo+2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
    return lo,hi
l2,u2=log_from_atanh(F(1,3))
l3,u3=log_from_atanh(F(1,2))
loglo,loghi=4*l2+3*l3,4*u2+3*u3
hlo,hhi=sqrt_bracket(norm2)
scale=10**10
kl_raw,ku_raw=4*loglo*hlo,4*loghi*hhi
kl=F(kl_raw*scale//1,scale)
ku=F(ku_raw*scale//1+1,scale)
assert 0<kl<ku<168

@lru_cache(None)
def h0(n):
    return haar((n,0,0,0))
def moments(k,degree=320):
    vals=[F(0)]*9; term=F(1)
    for n in range(degree+1):
        for j in range(9):
            if (n+j)%2==0: vals[j]+=term*h0(n+j)
        term*=k/F(n+1)
    tail=term/(1-k/F(degree+2))
    assert k<degree+2
    return vals,tail
low,tl=moments(kl)
high,th=moments(ku)
assert low[0]>1
moment_intervals=[]
for j in range(1,9):
    lo=low[j]/(high[0]+th)
    hi=(high[j]+th)/low[0]
    assert 0<lo<hi<1
    sc=10**9
    outlo=F(lo*sc//1,sc); outhi=F(hi*sc//1+1,sc)
    moment_intervals.append({"power":j,"lower":str(outlo),"upper":str(outhi)})
assert moment_intervals[1]["power"]==2

print(json.dumps({
    "status":"PASS",
    "arithmetic":"exact fractions and Gaussian rationals; no floats",
    "new_literal_endpoint_updates":rank_checks,
    "thermal_seam_signs":[-1,1],
    "noncompact_rank_countercontrol":True,
    "haar_sphere_monomial_identities":haar_checks,
    "adjoint_character_moments":[str(x) for x in character_moments],
    "uniform_reference":{"mass":"s=t+4/V","q_upper":"1","source_pair_upper":"3/4","K_upper":"81"},
    "negative_patch":{
        "N":N,"V":V,"epsilon":str(eps),
        "one_link_probability_upper":str(d),
        "one_link_upper_less_than":"1/10^36",
        "mu_s_patch_upper_less_than":"10^-5015306502144",
        "scalar_log_cost_at_t0_less_than":42000000,
        "scalar_log_cost_whole_window_less_than":162000000,
        "actual_physical_signed_loss_and_source_patch_upper_less_than":"10^-5000000000000",
        "scope":"fixed original link patch; all0<=t<=1/2592 at beta=4log432; not entire negative event"
    },
    "actual_original_staple_heatbath":{
        "direction":0,"kappa_lower":str(kl),"kappa_upper":str(ku),
        "series_degree":320,"moments":moment_intervals,
        "scope":"original pure-gauge one-link conditional at the negative witness exterior, not a fermion or full-gauge average"
    },
    "blind_absolute_error":{"best_certified_coefficient":"42/29","uniform_c4_coefficient":"8/5","cannot_certify_positivity_from_that_budget":True},
    "definition_helper_sha256":hashlib.sha256(helper_path.read_bytes()).hexdigest(),
    "original_witness_data_sha256":hashlib.sha256(witness_path.read_bytes()).hexdigest(),
    "old_verifiers_executed":False
},indent=2))
