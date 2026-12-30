#!/usr/bin/env python3
"""Exact independent check: anchored coefficient vs literal nilpotent exp(D).
No physical source coefficient is manufactured: finite synthetic even inputs.
"""
from itertools import product
from functools import lru_cache
from fractions import Fraction
from math import factorial

def sign(w,mask):
    return (-1)**sum(w[i][1]*w[j][1] for i in range(len(w)) for j in range(i+1,len(w))
                      if not mask[i] and mask[j])
def split(w):
    for mask in product((0,1),repeat=len(w)):
        yield tuple(x for x,b in zip(w,mask) if b),tuple(x for x,b in zip(w,mask) if not b),sign(w,mask)

def D(w,permit_mixed=False,permit_odd=False):
    if not w: return 0
    if not permit_odd and sum(x[1] for x in w)%2: return 0
    if not permit_mixed and len({x[2] for x in w})>1: return 0
    return 1+sum((i+1)*(x[0]+2*x[1]+x[2]) for i,x in enumerate(w))%5

def evals(permit_mixed=False,permit_odd=False):
    @lru_cache(None)
    def anchor(w):
        if not w:return 1
        return sum(s*D((w[0],)+p,permit_mixed,permit_odd)*anchor(q) for p,q,s in split(w[1:]))
    @lru_cache(None)
    def power(w,n):
        if n==0:return int(not w)
        if n>len(w):return 0
        return sum(s*D(p,permit_mixed,permit_odd)*power(q,n-1) for p,q,s in split(w) if p)
    def exponential(w):return sum((Fraction(power(w,k), factorial(k)) for k in range(len(w)+1)),Fraction(0))
    return anchor,exponential

anchor,exponential=evals()
count=0; witnesses={}
for n in range(4):
    for m in range(4):
        for bits in product((0,1),repeat=n+m):
            u=tuple((i,bits[i],0) for i in range(n))
            v=tuple((n+j,bits[n+j],1) for j in range(m))
            x=u+v
            a=anchor(x); e=exponential(x)
            assert a==e,(x,a,e)
            assert a==anchor(u)*anchor(v)
            if sum(bits)%2:assert a==0
            count+=1
            if 'crossing_D' not in witnesses:
                A,B=evals(permit_mixed=True)
                if A(x)!=A(u)*A(v):witnesses['crossing_D']=(u,v,A(x),A(u)*A(v))
            if 'odd_D' not in witnesses:
                A,B=evals(permit_odd=True)
                if A(x)!=B(x):witnesses['odd_D']=(u,v,A(x),B(x))
assert len(witnesses)==2
print(f'PASS: {count} exact Gaussian-free rational/integer coefficients: anchored recurrence = finite nilpotent exp(D), separated factor, parity')
for name,w in witnesses.items():print(f'KILLED {name}: u={w[0]}, v={w[1]}, left={w[2]}, right={w[3]}')
