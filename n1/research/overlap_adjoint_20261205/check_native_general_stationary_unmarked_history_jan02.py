#!/usr/bin/env python3
"""Exact recurrence/rate/long-moment and simultaneous-fit finite diagnostics."""
from fractions import Fraction as F
from random import Random
import math
rng=Random(20270102)
n=0
for L in [9,81,729,6561]:
    for d in list(range(1,math.isqrt(L)+1))+[math.isqrt(L),L,10*L]:
        if d<=math.isqrt(L):
            w=F(L**4*d,L**5*(1+d));assert w<=F(1,L)
        else:
            w=F(1,1+d)+F(d,L*(1+d));assert w<=F(2,math.isqrt(L))
        n+=1
# Triangular plateau radius/rate recovery. Inputs are deliberately above
# the next plateau radius, which is recovered after finite steps.
rec=0
for _ in range(50):
    B=F(rng.randrange(4,80));gamma=B/4
    incoming=F(rng.randrange(100,100000));a=F(1,2**rng.randrange(2,20))
    ceiling=F(1,4);L=81
    steps=0
    while incoming>B or a<ceiling:
        aout=min(2*a,ceiling)
        assert 6*aout<=L*a
        a=aout;incoming=incoming/4+gamma;steps+=1
        assert steps<100
    for _ in range(4):
        incoming=incoming/4+gamma
        assert incoming<=B
    rec+=1

# Toy actual-direction dependencies satisfying the original type:
# delta_s reads only finer variables, each with small d_s and one summed bound.
# Exact affine fixed point, check adjacent physical equations and response.
N=8
centers=[F(1000+10*k) for k in range(N+1)]
r=[F(1+k,2) for k in range(N+1)]
ds=[F(1,100000*(1+k)) for k in range(N)]
assert all(4*ds[k]<=r[k+1]-r[k] for k in range(N))
assert sum(ds[k]/r[k+1] for k in range(N))<F(1,400)
def Delta(s,b):
    return ds[s]/2+(b[-1]-centers[-1])*ds[s]/(4*r[-1])
def phi(b,delta):
    return [centers[t]+delta+sum((Delta(s,b) for s in range(t)),F(0)) for t in range(N+1)]
def solve(delta):
    # phi_N is affine in b_N only in this diagnostic, so solve exactly.
    k=sum(ds[s]/(4*r[-1]) for s in range(N))
    n=centers[-1]+(delta+sum(ds)/2)/(1-k)
    out=phi([centers[0]]*N+[n],delta)
    assert phi(out,delta)==out
    assert all(abs(x-c)<rr for x,c,rr in zip(out,centers,r))
    for t in range(N):
        m=centers[t]-centers[t+1]
        assert out[t]==out[t+1]+m-Delta(t,out)
    return out
v0=solve(F(0));v1=solve(F(1,100))
assert max(abs(b-a-F(1,100)) for a,b in zip(v0,v1))<=F(1,39900)
print(f"PASS: {n} exact scalar inherited moment inequalities, {rec} finite plateau radius/rate recovery diagnostics, exact affine simultaneous-fit/adjacent-match/response replay")
