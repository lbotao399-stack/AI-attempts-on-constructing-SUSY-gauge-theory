#!/usr/bin/env python3
"""Exact scaling and logical conditions of the multi-loop Haar estimate."""
from fractions import Fraction as Q
from itertools import permutations, product
checks=0
for m in range(2,7):
    for aa0 in ((Q(1,10),Q(1,4),Q(1,2),Q(3,4),Q(1),Q(1,3)),):
        aa=aa0[:m]
        zmax=max(aa)
        ix=aa.index(zmax)
        for axes in product((Q(0),Q(1,3),Q(2,3),Q(1)),repeat=m-1):
            for a,d in zip(aa[:ix]+aa[ix+1:],axes):
                assert 4*min(a,zmax)*(1-abs(d))==4*a*(1-abs(d))
                checks+=1
    dim=3*m
    p=Q(2*dim,dim-1)
    assert 1-2/p==Q(1,dim)
    checks+=1
m,a,b=7,Q(1,4),Q(12,7)
g=Q(m-1,3*m)
assert a+b-2==-Q(1,28)
assert Q(3,2)*a-b*g==-Q(45,392)
assert (Q(3,2)-2)*a==-Q(1,8)
assert Q(3,2)*a-1==-Q(5,8)
checks+=4
print(f"PASS: {checks} exact multi-loop tag inequalities and scale checks")
