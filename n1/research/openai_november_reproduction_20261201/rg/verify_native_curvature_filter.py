#!/usr/bin/env python3
"""Polynomial audits of the normalized scale-three filter; no gauge samples."""
from fractions import Fraction
from collections import defaultdict

def mul(a,b):
    out=defaultdict(Fraction)
    for i,u in a.items():
        for j,v in b.items(): out[i+j]+=u*v
    return dict(out)

def power(a,j):
    x={0:Fraction(1)}
    for _ in range(j): x=mul(x,a)
    return x

def uniform(b,center=True):
    lo=-(b//2) if center else 0
    return {k:Fraction(1,b) for k in range(lo,lo+b)}

checks=0
for depth in range(1,6):
    b=3**depth
    for center in (False,True):
        u={0:Fraction(1)}
        for j in range(depth):
            u=mul(u,{3**j*k:v for k,v in uniform(3,center).items()})
        assert u==uniform(b,center)
        checks+=1
    for order in (1,2,4,5):
        u={0:Fraction(1)}
        for j in range(depth):
            u=mul(u,power({3**j*k:v for k,v in uniform(3).items()},order))
        assert u==power(uniform(b),order)
        checks+=1
    box={i:Fraction(1) for i in range(b)}
    assert mul({0:Fraction(-1),1:Fraction(1)},box)=={0:-1,b:1,**{i:0 for i in range(1,b)}}
    checks+=1
print(f"{checks} exact centered/window/telescoping groups passed")
