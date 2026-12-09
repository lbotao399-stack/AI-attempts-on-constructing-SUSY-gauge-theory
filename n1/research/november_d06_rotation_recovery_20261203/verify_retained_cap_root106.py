#!/usr/bin/env python3
"""Exact finite controls for actual one-edge cap obstruction, not a physical ensemble simulation."""
from fractions import Fraction as F
from itertools import product
q1=(F(24,25),F(7,25),F(0),F(0))
q2=(F(24,25),F(-7,25),F(0),F(0))
def dist2(a,b):return sum((x-y)**2 for x,y in zip(a,b))
assert sum(x*x for x in q1)==1==sum(x*x for x in q2)
assert dist2(q1,q2)==F(14,25)**2
assert 2*(F(1,8)+F(1,16))<F(14,25)
assert dist2(q1,(1,0,0,0))==F(2,25)<F(1,9)
assert F(1,3)+F(1,16)<F(1,2)
assert F(1,2)**2/2==F(1,8)
def edge(x,i,N):
    y=list(x);y[i]=(y[i]+1)%N;return (tuple(x),i),tuple(y)
def face(x,i,j,N):
    e,a=edge(x,i,N);f,b=edge(x,j,N)
    g,_=edge(a,j,N);h,_=edge(b,i,N)
    return {e,f,g,h}
count=0
for N in range(4,13):
    for i,j in [(0,1),(1,3),(2,3)]:
        R=[range(N) if k not in (i,j) else range(0,2*(N//2),2) for k in range(4)]
        indices=list(product(*R));seen=set()
        for x in indices:
            e=face(x,i,j,N)
            assert len(e)==4 and not seen.intersection(e);seen|=e
        assert len(indices)==(N//2)**2*N*N
        count+=len(indices)
for b in range(4,80):
    assert (b//2)**2*(b*b)>=F(b**4,9)
# Decimal-independent exponent costs at K=1; arbitrary disjoint sets.
assert F(4)-F(4,8)==F(7,2)
assert 4*F(1,4)-F(1,2)==F(1,2)
# Delta-dependent tiny collar: geodesic cap geometry and exponent
for d in (F(1,8),F(1,40),F(1,100)):
    assert 8*d>2*(2*d+d) and 5*d<=1
    assert 4*F(25,2)*d*d<1
print(f"PASS {count} edge-disjoint actual coarse plaquettes in 27 packings; rational two-cap and delta-dependent collar rate checks")
