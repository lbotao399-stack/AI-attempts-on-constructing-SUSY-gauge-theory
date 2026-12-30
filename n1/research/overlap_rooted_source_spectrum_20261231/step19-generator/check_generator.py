#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sympy as sp
t,h=sp.symbols("t h",nonnegative=True,real=True)
A=(1-sp.exp(-(1+h)))/(1+h); B=1-sp.exp(-(1+h))
E=sp.exp(-t*h)
assert sp.simplify(sp.diff(E*A,t).subs(t,0)-(A-B))==0
assert sp.simplify((B-A)/A-h)==0
assert sp.simplify(sp.exp(t)*sp.integrate(sp.exp(-(1+h)*sp.Symbol("r",real=True)),
    (sp.Symbol("r",real=True),t,t+1))-E*A)==0
checks=3
# Exact rational algebra for arbitrary positive endpoint e=exp(-(1+h))
# viewed as an independent scalar. Does NOT claim these rational values
# themselves are exponentials for the chosen h.
for H in [Q(0),Q(1,3),Q(1),Q(2),Q(7),Q(100)]:
  for e in [Q(1,2),Q(1,5),Q(1,11),Q(1,100)]:
    b=1-e; a=b/(1+H)
    assert a>0 and b>0; checks+=1
    assert (b-a)/a==H; checks+=1
    assert b-a==H*a; checks+=1
    for v in [Q(-5),Q(0),Q(3,2),Q(7)]:
      assert H*(a*v)**2>=0; checks+=1
      assert H*(a*v)+a*v==b*v; checks+=1
      assert H*(a*v)==b*v-a*v; checks+=1
# mutations: wrong derivative sign; replacing B by unweighted I−E(1)
assert sp.simplify((A-B)/A+h)==0
assert sp.simplify((A-B)/A-h)!=0
assert sp.simplify((1-sp.exp(-h)-A)/A-h)!=0
# h=0 vacuum must have zero energy; wrong unweighted edge gives -1
assert sp.simplify(((B-A)/A).subs(h,0))==0
assert sp.simplify(((1-sp.exp(-h)-A)/A).subs(h,0))==-1
print(f"PASS: {checks} symbolic and exact rational generator checks, 2 detected sign/normalization mutations")
