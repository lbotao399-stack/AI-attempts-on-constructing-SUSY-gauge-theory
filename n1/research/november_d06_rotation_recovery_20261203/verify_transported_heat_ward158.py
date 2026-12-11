"""Exact Laurent derivative fixtures for normalized moving conditionals, not an SU(2) simulation."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from pathlib import Path
from sys import argv

pin={
 "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
 "marked_angular_flux150.md":"8c78149b5bbf8e5ce6f5f93d73200871c4cb854d",
 "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
 "relative_dense_heat157.md":"c20b65dc98efb3ad37268d173e7770dd4aedcece",
 "marked_bank_ward157.md":"0e060b7cdae5668324396f0f1dc502453fe51694",
 "covariant_translation_stress_dec09.md":"c0622959cf28b586e86b71bf18abdea4ca146998",
}
roots=[Path(x) for x in argv[1:]]
for f,h in pin.items():
    p=next(r/f for r in roots if (r/f).is_file())
    d=p.read_bytes()
    assert sha1(f"blob {len(d)}\0".encode()+d).hexdigest()==h, f

# Formal periodic Laurent calculus. Conditional normalization is exact: both one-variable
# marginals of rho are 1. We need not divide by rho to insert its weighted divergence.
def term(i,j,c=1):return {(i,j):F(c)}
def add(*args):
    r={}
    for z in args:
        for k,c in z.items():r[k]=r.get(k,F(0))+c
    return {k:c for k,c in r.items() if c}
def neg(x):return {k:-v for k,v in x.items()}
def mul(a,b):
    r={}
    for (i,j),c in a.items():
        for (k,l),d in b.items():
            z=(i+k,j+l)
            r[z]=r.get(z,F(0))+c*d
    return {k:c for k,c in r.items() if c}
def deriv(a,k):return {x:v*x[k] for x,v in a.items() if x[k]}
def ct(a,k):return {x:v for x,v in a.items() if x[k]==0}
def cc(a):return a.get((0,0),F(0))
def dot(a,b,rho):return cc(mul(rho,mul(a,b)))
def P(f,k,rho):return ct(mul(rho,f),k)
def Y(f,v):return add(*[mul(v[k],deriv(f,k)) for k in (0,1)])

outer=case=nontriv=defects=0
for eta,i,j,act in product([F(1,20),F(2,23),F(1,10)],[-2,-1,0,1,2],[-2,-1,0,1,2],[0,1]):
    rho=add(term(0,0),mul(add(term(-1,0,eta),term(1,0,eta)),add(term(0,1),term(0,-1))))
    assert ct(rho,0)==ct(rho,1)==term(0,0)
    vec=[add(term(i,j),term(-j,i,F(2,3)),term(0,1,F(3,4))),
         add(term(j,-i),term(i,-j,F(4,5)),term(1,0,-F(5,7)))]
    rho_d=add(*[deriv(mul(rho,vec[k]),k) for k in (0,1)])
    assert cc(rho_d)==0
    for k,l in product([-2,-1,1,2],repeat=2):
        f=add(term(k,l),term(-k,0,F(-1,4)),term(0,-l,F(2,3)))
        h=add(term(-l,k),term(0,1,F(3,8)),term(1,1,F(2,7)))
        pf,ph=P(f,act,rho),P(h,act,rho)
        rf,rh=add(f,neg(pf)),add(h,neg(ph))
        assert P(pf,act,rho)==pf and P(ph,act,rho)==ph
        assert P(rf,act,rho)==P(rh,act,rho)=={}
        # positive pushforward score is -d, and two product-rule conditional factors.
        p_dot_h=add(neg(ct(mul(rho_d,h),act)),mul(ph,ct(rho_d,act)))
        moved=add(Y(ph,vec),neg(P(Y(h,vec),act,rho)),p_dot_h)
        eq=dot(f,moved,rho)
        assert eq==dot(rf,Y(ph,vec),rho)+dot(Y(pf,vec),rh,rho)
        if eq:nontriv+=1
        if p_dot_h:defects+=1
        case+=1
    outer+=1
assert nontriv>0 and defects>0

rates=0
for h in range(7,15):
    # t=a^-alpha, physical shear magnitude a^-1, global mark cardinal O(N^2).
    a=F(h,10)
    assert F(547,16)-16>0
    if a<F(547,48)-F(44,5)/3:
        assert (F(547,16)-24-3*a)/2-F(12,5)>0
    rates+=1
assert (F(547,16)-24-3*F(41,30))/2-F(12,5)==F(103,160)
assert F(41,30)-F(2,5)-1==-F(1,30)
print(f"PASS {len(pin)} exact pins; {case} normalized moving-conditional Laurent products ({nontriv} nonzero, {defects} active score terms); {rates} heat/rare exponent guards.")
