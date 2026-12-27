#!/usr/bin/env python3
"""Exact rational regression for adaptive transverse conformal vector and mixed-source weights.
Not a proof of the interacting RG bounds."""
from fractions import Fraction as F
from random import Random
import itertools
rng=Random(538271)
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def sub(u,v):return [x-y for x,y in zip(u,v)]
def mul(a,u):return [a*x for x in u]
def add(u,v):return [x+y for x,y in zip(u,v)]
def vec(): return [F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(4)]
for _ in range(1000):
    u=vec()
    if not dot(u,u):continue
    b0=vec();b=sub(b0,mul(dot(b0,u)/dot(u,u),u))
    assert dot(b,u)==0
    def field(z):
        d=dot(b,z);return sub(mul(2*d,z),mul(dot(z,z),b))
    def jac(z):
        d=dot(b,z)
        return [[2*b[j]*z[i]+2*d*(i==j)-2*b[i]*z[j] for j in range(4)] for i in range(4)]
    z=vec();J=jac(z);sig=2*dot(b,z)
    assert all(J[i][j]+J[j][i]==2*sig*(i==j) for i,j in itertools.product(range(4),repeat=2))
    assert field([F(0)]*4)==[0]*4 and all(not t for row in jac([F(0)]*4) for t in row)
    assert field(u)==mul(-dot(u,u),b)
    J=jac(u)
    assert all(J[i][j]+J[j][i]==0 for i,j in itertools.product(range(4),repeat=2))
# Weight exponent in 1/5 units, with 4δ=1/5 and 14/5 cell exponent.
def exponent(I,q,c,s,s0):
    qmax={}
    for i in I:qmax[c[i]]=max(qmax.get(c[i],0),q[i])
    return -sum(max(0,s-q[i]) for i in I)+14*sum(max(0,m-max(s,s0)) for m in qmax.values())
for _ in range(5000):
    n=rng.randrange(1,9)
    q=[rng.randrange(0,50) for _ in range(n)];c=[rng.randrange(0,4) for _ in range(n)]
    inds=list(range(n));rng.shuffle(inds);cut=rng.randrange(0,n+1);A=set(inds[:cut]);B=set(inds[cut:])
    s=rng.randrange(0,55);s0=rng.randrange(0,6)
    assert exponent(A|B,q,c,s,s0)<=exponent(A,q,c,s,s0)+exponent(B,q,c,s,s0)
    m=len({c[i] for i in A|B})
    assert 0<=exponent(A|B,q,c,s,s0)-exponent(A|B,q,c,s+1,s0)<=n+14*m
print("PASS: 1000 exact rational conformal-vector and 5000 integer weight cases; no interacting estimate tested")
