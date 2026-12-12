#!/usr/bin/env python3
"""R165 exact normalized mixed and second quotient jets; not a simulation."""
from fractions import Fraction as Q
from itertools import product
states = tuple(product((-1,1), repeat=3))
def dot(w,f):
    return sum(v*t for v,t in zip(w,f))
def m(w,f):
    return dot(w,f)/sum(w)
def cov(w,f,g):
    return m(w,[v*t for v,t in zip(f,g)])-m(w,f)*m(w,g)
def l2(w,D,H,C):
    return m(w,[c+u*v for c,u,v in zip(C,D,H)])-m(w,D)*m(w,H)
def tuple_add(a,b):
    return [u+v for u,v in zip(a,b)]
n=0
for aa,bb,cc,dd in product(range(-2,3), repeat=4):
    gauge0=[Q(9+2*x+3*y+t) for x,y,t in states]
    fermion0=[Q(7+2*x*y+x*t-y*t) for x,y,t in states]
    act=[g*f for g,f in zip(gauge0,fermion0)]
    ga=[aa*x+bb*y for x,y,t in states]
    gaa=[dd*x+bb*t for x,y,t in states]
    fa=[bb*x*y+cc*y*t for x,y,t in states]
    faa=[aa*x*t+cc*y for x,y,t in states]
    fh=[aa*x+dd*y*t for x,y,t in states]
    fk=[bb*y+cc*x*t for x,y,t in states]
    fha=[cc*x*y*t+bb*x*t for x,y,t in states]
    fhk=[cc*x+aa*y for x,y,t in states]
    full_a=tuple_add(ga,fa)
    direct=l2(act,full_a,full_a,tuple_add(gaa,faa))-l2(gauge0,ga,ga,gaa)
    split=m(act,faa)+m(act,gaa)-m(gauge0,gaa)+cov(act,full_a,full_a)-cov(gauge0,ga,ga)
    assert split==direct
    assert l2(act,fh,full_a,fha)==m(act,fha)+cov(act,fh,full_a)
    assert l2(act,fh,fk,fhk)==m(act,fhk)+cov(act,fh,fk)
    assert m(act,gaa)-m(gauge0,gaa)==dd*(m(gauge0,[1-x for x,y,t in states])-m(act,[1-x for x,y,t in states]))+bb*(m(gauge0,[1-t for x,y,t in states])-m(act,[1-t for x,y,t in states]))
    n+=1
assert n==625
print("R165 retained fermion Hessian exact: 625 nonlinear normalized joint/mass/radial jet fixtures PASS")
