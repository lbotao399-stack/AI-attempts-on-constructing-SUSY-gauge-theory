#!/usr/bin/env python3
"""Exact finite projection and interval checks; not statistical simulation."""
from fractions import Fraction as Q
from math import isqrt

count = 0
for L in (256, 257, 384, 511, 512, 768, 1024):
    w=isqrt(L)
    cuts=range((L+2)//3, (2*L)//3+1)
    multi=[0]*L
    for c in cuts:
        right_start=c-w
        left_end=c+w
        assert max(left_end, L-right_start)*4 <= 3*L
        assert left_end-right_start==2*w
        for i in range(right_start,left_end):
            multi[i]+=1
    assert max(multi)<=2*w
    for i in range(L):
        assert Q(multi[i],len(cuts))<=Q(8*w,L)
    for k in range(L):
        L1={(k+j)%L for j in range(-w,L//2+w)}
        L2={(k+j)%L for j in range(L//2-w,L+w)}
        assert len(L1|L2)==L and len(L1&L2)==4*w
        assert max(len(L1),len(L2))*4<=3*L
        count+=1
q=Q
for m in range(1,20):
    a=q(1-m*m,1+m*m); b=q(2*m,1+m*m)
    assert a*a+b*b==1
    # For projections onto unit vectors e1 and (a,b), trace 2, det 1-a².
    assert (1+a)*(1-a)==b*b
    # The nonzero angle condition gives two-child complement loss 1-|a|.
    assert 2-max(1+a,1-a)==1-abs(a)
print(f"R166 singleton tensorization exact: {count} translated torus split fixtures, interval overlap multiplicities, 19 projection bounds PASS")
