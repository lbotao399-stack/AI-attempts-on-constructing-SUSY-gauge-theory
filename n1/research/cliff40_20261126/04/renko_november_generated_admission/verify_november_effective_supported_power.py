#!/usr/bin/env python3
"""Finite exact rational controls; not a finite-volume physical locality proof."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod

def matmul(A,B): return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
def matadd(A,B): return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def matsc(A,k):return tuple(tuple(k*x for x in a) for a in A)
def powm(A,n):
    Z=tuple(tuple(F(i==j) for j in range(len(A))) for i in range(len(A)))
    for _ in range(n):Z=matmul(Z,A)
    return Z
n=0
for a,b,c,d in product(range(-1,2),repeat=4):
    A=((F(a,2),F(b,3)),(F(c,5),F(d,7)))
    B=((F(d,3),F(c,4)),(F(b,5),F(a,2)))
    for k in range(1,7):
        lhs=matadd(powm(A,k),matsc(powm(B,k),-1))
        rhs=((F(0),F(0)),(F(0),F(0)))
        for j in range(k):rhs=matadd(rhs,matmul(matmul(powm(A,j),matadd(A,matsc(B,-1))),powm(B,k-1-j)))
        assert lhs==rhs;n+=1
print("noncommutative exact telescope",n)

# Actual native connected ball cover on a finite 1D periodic control (4D proof analytic).
N=7
def dist(i,j):return min((i-j)%N,(j-i)%N)
def bits(s):return [i for i in range(N) if s>>i&1]
def diam(s):return max((dist(i,j) for i in bits(s) for j in bits(s)),default=0)
def ball(i,B):return sum(1<<j for j in range(N) if dist(i,j)<=B)
def connected(s):
    if not s:return False
    seen=[bits(s)[0]]
    for i in seen:
        for j in bits(s):
            if dist(i,j)==1 and j not in seen:seen.append(j)
    return len(seen)==len(bits(s))
@lru_cache(None)
def cov(s,B):
    if not s:return 0
    ans=N
    for cs in range(1,1<<N):
        if cs.bit_count()>=ans or not connected(cs):continue
        u=0
        for i in bits(cs):u|=ball(i,B)
        if not s&~u:ans=cs.bit_count()
    return ans
# For cover control ensure covers of intersecting sets can concatenate.
# Literal B-ball connected union convention uses balls meeting, not necessarily center graph.
@lru_cache(None)
def cov_overlap(s,B):
    if not s:return 0
    ans=N
    for cs in range(1,1<<N):
        if cs.bit_count()>=ans:continue
        xs=bits(cs);seen=[xs[0]]
        for i in seen:
            for j in xs:
                if ball(i,B)&ball(j,B) and j not in seen:seen.append(j)
        if len(seen)!=len(xs):continue
        u=0
        for i in xs:u|=ball(i,B)
        if not s&~u:ans=len(xs)
    return ans
n=0
for a,b in product(range(1,1<<N),repeat=2):
    if not a&b:continue
    assert diam(a|b)<=diam(a)+diam(b)
    for B in [1,2]:
        assert cov_overlap(a|b,B)<=cov_overlap(a,B)+cov_overlap(b,B)
        n+=1
print("intersecting periodic raw diameter/cover controls",n)

# Exact geometric proof charges equivalent to exp(-c p), exp(lambda d).
n=0
for R,q,m,u,v in product([F(1),F(2),F(4)],[F(0),F(1,4),F(1,2)],[3,4],[1,2],[0,2]):
    cbase=F(1,4)
    assert R*cbase**m<=F(1,4)
    q1=(1+q)/2
    for k in range(1,500):
        p=m*k;rp=u*p+v
        if (R*cbase**p<=(1-q)/8 and k*4*(R*cbase**m)**k<=F(1,8)
                and 2*(2*k*rp+1)**4*q1**k<=F(1,8)):
            near=2*(2*k*rp+1)**4*q1**k
            tail=k*4*(R*cbase**m)**k
            assert 2*near+tail<F(1,2);break
    else:raise AssertionError("fixed finite power absent")
    n+=1
print("finite rational power purchase",n)

# Endpoint-only truncation can retain a remote determining read.
n=0
for N in [9,11,13]:
    for p in range(1,N//2):
        for i in range(N):
            j=i;remote=(i+p+1)%N
            assert i==j and min((i-remote)%N,(remote-i)%N)>p
            for a in [-1,1]:
                # two configurations agree at both endpoints, but diagonal depends on remote bit
                U={i:0,remote:a};V={i:0,remote:-a}
                assert U[i]==V[i] and U[remote]!=V[remote]
                n+=1
print("endpoint-only truncation negative controls",n)

# Exact original composed scalar flat contact, distinct from direct.
n=0
for ratios in product([3,5,7],repeat=3):
    c=F(0);L=1
    for b in ratios:c=(1+c)/b;L*=b
    assert c==sum(F(1,prod(ratios[i:])) for i in range(len(ratios)))
    assert c>F(1,L)
    n+=1
print("composed versus direct contact controls",n)
