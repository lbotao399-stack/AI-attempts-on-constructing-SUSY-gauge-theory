#!/usr/bin/env python3
"""Finite rational controls only; no simulation of a continuum Wilson law."""
from fractions import Fraction as F
from math import comb
from random import Random
from itertools import product
rng=Random(6104)
def chk(ok):
    if not ok: raise AssertionError
def weights(j):
    return [F(comb(2*j,j),4**j)]+[F(2*comb(2*j,j+l),4**j) for l in range(1,j+1)]
def cheb(x,d):
    a=[F(1)]
    if d: a+=[x]
    while len(a)<=d: a.append(2*x*a[-1]-a[-2])
    return a
n=0
for j in range(25):
    w=weights(j);chk(all(q>=0 for q in w) and sum(w)==1)
    for den in (3,7,11):
        for i in range(-den,den+1):
            x=F(i,den);T=(1+x)/2;C=cheb(x,j)
            chk(T**j==sum(s*t for s,t in zip(w,C)))
            for r in range(j+1):
                trunc=sum(w[l]*C[l] for l in range(r+1))
                chk(abs(T**j-trunc)<=sum(w[r+1:]))
                n+=1
def match(a):
    if not a:
        yield 1,()
    else:
        for j in range(1,len(a)):
            for s,pp in match(a[1:j]+a[j+1:]):
                yield (-1)**(j-1)*s,((a[0],a[j]),)+pp
def pf(A,K):
    return sum(s*prod(A[i][j] for i,j in p) for s,p in match(tuple(K)))
def prod(v):
    q=1
    for t in v:q*=t
    return q
m=0
for l,r in product((0,2,4,6),(0,2,4)):
    for _ in range(4):
        M=l+r;A=[[0 for j in range(M)] for i in range(M)]
        for i in range(M):
            for j in range(i):
                A[i][j]=F(rng.randint(-4,4),rng.randint(1,5));A[j][i]=-A[i][j]
        u=pf(A,range(l));v=pf(A,range(l,M));cro=0;ic=0
        for s,pp in match(tuple(range(M))):
            k=sum(i<l<=j for i,j in pp)
            chk(k%2==0);m+=1
            z=s*prod(A[i][j] for i,j in pp)
            if k:cro+=z
            else:ic+=z
        chk(ic==u*v)
        a=F(rng.randint(-4,4),3);b=F(rng.randint(-3,3),4)
        chk(pf(A,range(M))-a*v-u*b+a*b==(u-a)*(v-b)+cro)
# Banded inverse polynomial: Q=D^T D may have range two; assert geometric
# vs untruncated Chebyshev matrix G, then verify range of each compression.
def add(A,B,c=F(1)):return [[x+c*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scale(A,s):return [[s*x for x in a] for a in A]
def mul(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
qcases=0
for size in (7,11,13):
    I=[[F(i==j) for j in range(size)] for i in range(size)]
    D=[[F(1,3) if i==j else F(1,7) if i==j+1 else F(-1,5) if i+1==j else F(0) for j in range(size)] for i in range(size)]
    Dstar=list(zip(*D));Q=mul(Dstar,D)
    T=add(I,Q,-1);H=add(scale(T,2),I,-1)
    C=[I,H]; G=I; power=I
    for j in range(1,6):
        if j>=len(C): C.append(add(scale(mul(H,C[-1]),2),C[-2],-1))
        power=mul(T,power);G=add(G,power)
        for r in range(j+1):
            S=scale(I,0)
            for t in range(j+1):
                w=weights(t)
                for k in range(min(t,r)+1): S=add(S,C[k],w[k])
            if r==j: chk(S==G and mul(Q,S)==add(I,mul(T,power),-1))
            mat=mul(S,Dstar)
            chk(all(mat[i][h]==0 for i in range(size) for h in range(size) if abs(i-h)>2*r+1))
            qcases+=1
print(f"PASS {n} rational Chebyshev tail checks, {m} signed Wick matching controls, {qcases} non-diagonal inverse/range cases")
