#!/usr/bin/env python3
"""Exact finite support checks for the auxiliary Haar-ball proof.
Finite rational controls only: not a numerical simulation of the Wilson law,
not a formal proof of Haar integration or asymptotic uniformity.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

checks = {}
def ok(name, result):
    assert result, name
    checks[name] = checks.get(name, 0) + 1

# Normalized SU(2) characters U_n(t)/(n+1), with t=cos(theta).
# Exact quadratic-in-angle proxy: 1-chi_n/(n+1) >= (1-t)/(n+1)
# on these near-identity rational samples, validated independently via cos recurrence.
for n in range(1, 17):
    for q in range(20, 81):
        t = Q(q*q-1, q*q+1)
        cos = [Q(1), t]
        for _ in range(2, n+1):
            cos.append(2*t*cos[-1]-cos[-2])
        u = [Q(1), 2*t]
        for _ in range(2, n+1):
            u.append(2*t*u[-1]-u[-2])
        trace = sum(cos[abs(n-2*k)] for k in range(n+1))
        ok("character weights", trace == u[n])
        ok("near identity deficit", Q(0) <= trace/(n+1) <= 1-(1-t)/(n+1))

# Independent quaternions, exact expected ordered product vs product of expectations.
def qadd(a,b): return tuple(x+y for x,y in zip(a,b))
def qscale(c,a): return tuple(c*x for x in a)
def qmul(a,b):
    x,y,z,w = a; X,Y,Z,W = b
    return (x*X-y*Y-z*Z-w*W,x*Y+y*X+z*W-w*Z,
            x*Z-y*W+z*X+w*Y,x*W+y*Z-z*Y+w*X)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
one=(Q(1),Q(0),Q(0),Q(0)); zero=tuple(Q(0) for _ in range(4))
def qs(v):
    s=sum(x*x for x in v); return ((1-s)/(1+s), *(2*x/(1+s) for x in v))
def mean(vs):
    z=zero
    for v in vs: z=qadd(z,v)
    return qscale(Q(1,len(vs)),z)
for q in range(7,22):
    a=Q(1,q)
    points=[qs((a,0,0)),qs((0,a,0)),qs((-a,0,0))]
    others=[qs((0,0,a)),qs((0,-a,0)),qs((0,0,-a))]
    fixed=qs((Q(2,5),Q(1,7),0))
    for x in points+others+[fixed]:
        ok("unit and inverse", qmul(x,conj(x))==one)
    for r,s in product([False,True],repeat=2):
        A=[conj(x) if r else x for x in points]
        B=[conj(x) if s else x for x in others]
        actual=mean([qmul(qmul(x,fixed),y) for x,y in product(A,B)])
        expected=qmul(qmul(mean(A),fixed),mean(B))
        ok("ordered factors", actual==expected)

# Exact compressed determinant relative factorization.
# Arbitrary rational block matrices; this is not a Wilson determinant fixture.
def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def mul(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def det(A):
    A=[r[:] for r in A]; n=len(A); out=Q(1)
    for k in range(n):
        rows=[i for i in range(k,n) if A[i][k]]
        if not rows:return Q(0)
        j=rows[0]
        if j!=k:A[j],A[k]=A[k],A[j];out=-out
        p=A[k][k]; out*=p
        for i in range(k+1,n):
            f=A[i][k]/p
            for j in range(k+1,n): A[i][j]-=f*A[k][j]
            A[i][k]=Q(0)
    return out
def inv(A):
    n=len(A); B=[row[:] + e for row,e in zip(A,eye(n))]
    for k in range(n):
        j=next(i for i in range(k,n) if B[i][k]); B[j],B[k]=B[k],B[j]
        p=B[k][k];B[k]=[v/p for v in B[k]]
        for i in range(n):
            if i!=k:
                f=B[i][k];B[i]=[x-f*y for x,y in zip(B[i],B[k])]
    return [r[n:] for r in B]
rng=Random(30074)
for _ in range(120):
    n=6; G=[[Q(1 if i==j else 0)+Q(rng.randint(-4,4),100) for j in range(n)]for i in range(n)]
    E=eye(n)
    for i in range(n):
        for j in range(n):
            E[i][j]=Q(rng.randint(-4,4),40) if i//2==j//2 and i<4 else Q(0)
    M=add(eye(n),mul(G,E))
    comp=[r[:4] for r in M[:4]]
    dprod=Q(1)
    diag=eye(4)
    for k in (0,2):
        b=[r[k:k+2] for r in comp[k:k+2]]
        dprod*=det(b)
        for i in range(2):
            for j in range(2):diag[k+i][k+j]=b[i][j]
    ok("compression",det(M)==det(comp))
    ok("block determinant factorization",det(comp)==dprod*det(mul(inv(diag),comp)))

# Finite symmetric normalized auxiliary-center kernel restores signed marginal;
# unsafe contexts have support only among designated actual nongood states.
for M in range(5,25):
    p=[Q(2+(i%3)) if i not in (0,1) else Q(-1,5) for i in range(M)]
    # Circular balls: K(u,b)=1/3 if distance≤1. Good state has safe centers within 1.
    K=lambda u,b: Q(1,3) if min((u-b)%M,(b-u)%M)<=1 else Q(0)
    for i in range(M):
        ok("signed joint marginal",sum(p[i]*K(i,b) for b in range(M))==p[i])
    safe={b for u in range(2,M) for b in range(M) if K(u,b)}
    bad=sum(abs(p[u])*K(u,b) for u,b in product(range(M),repeat=2) if b not in safe)
    ok("unsafe mass cost",bad<=sum(abs(p[u]) for u in (0,1)))

# Periodic packing check, 4D candidate links up to orientation along e1.
def dist(x,y,N):return sum(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
def end(x,N):return ((x[0]+1)%N,*x[1:])
def edist(x,y,N):return min(dist(a,b,N) for a,b in product((x,end(x,N)),(y,end(y,N))))
for N in (5,7,9):
    candidates=list(product(range(N),repeat=4))
    # Small sparse sample, including wrap-adjacent links.
    for r in (1,2,3):
        active=candidates[::max(1,N-3)]
        selected=[]
        for x in active:
            if all(edist(x,y,N)>=r for y in selected): selected.append(x)
        ok("packing separation",all(edist(x,y,N)>=r for i,x in enumerate(selected) for y in selected[:i]))
        ok("packing maximal cover",all(any(edist(x,y,N)<r for y in selected) for x in active))
        ok("packing coarse bound",len(active)<=len(selected)*4*(2*r+3)**4)

print("EXACT FINITE CHECKS:",checks,"TOTAL",sum(checks.values()))
