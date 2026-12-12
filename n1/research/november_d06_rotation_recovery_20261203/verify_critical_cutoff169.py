#!/usr/bin/env python3
"""Finite exact constituent checks for the sliding trace and hard-gap invoice."""
import sympy as S
from fractions import Fraction as Q
from itertools import product
from math import prod
g=S.diag(1,-1)
I=S.eye(2)
j=0
for a,b,c,d,u in product((-1,0,1),(-1,0,1),(-1,0,1),(4,5,6),(S.Rational(1,2),S.Integer(1),S.Integer(2))):
    h=S.Matrix([[a,S.I*b],[-S.I*b,c]])
    D=g*h
    b0=D+S.I*u*g
    v=b0.inv()
    p=(b0+d*I).inv()
    err=v-p-d*(p*p)-d*d*p*v*p
    assert all(S.simplify(x)==0 for x in err)
    j+=1
assert j==243
count=0
for s in product((Q(0),Q(1,4),Q(1),Q(2)),repeat=4):
    for u in (Q(1,8),Q(1,2),Q(1)):
        M=prod(max(a,u) for a in s)
        for bits in product((0,1),repeat=4):
            k=sum(bits)
            term=prod(a for a,t in zip(s,bits) if not t)
            assert term*u**k <= M
            count+=1
assert count==12288
assert Q(6)-Q(3,20)>0 and (Q(6)-Q(3,20))**2>31
print("R169 exact critical cutoff: 243 matrix shift identities, 12288 clipped-complement budgets including singulars, spectral mark margin PASS")
