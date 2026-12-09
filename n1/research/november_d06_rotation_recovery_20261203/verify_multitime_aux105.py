#!/usr/bin/env python3
"""Exact finite algebra supporting R105. Not a simulation of Wilson long mixing."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod
rng=Random(105_300)
# Pfaffian over original ordered slots, arbitrary ordering, and disconnected slot graph.
def pf(a, ids):
    if not ids:return F(1)
    if len(ids)%2:return F(0)
    return sum((-1)**(j-1)*a[ids[0]][ids[j]]*pf(a,ids[1:j]+ids[j+1:])
               for j in range(1,len(ids)))
def parity(p):return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def randf():return F(rng.randrange(-8,9),rng.randrange(1,8))
cases=0
for sizes in product(range(5), repeat=3):
    n=sum(sizes)
    if not n or n>10:continue
    labels=[c for c,s in enumerate(sizes) for _ in range(s)]
    for _ in range(6):
        rng.shuffle(labels)
        a=[[F(0) for _ in range(n)] for _ in range(n)]
        for i,j in combinations(range(n),2):
            a[i][j]=randf() if labels[i]==labels[j] else F(0)
            a[j][i]=-a[i][j]
        ids=tuple(range(n))
        groups=[tuple(i for i in ids if labels[i]==c) for c in range(3)]
        order=tuple(i for group in groups for i in group)
        val=pf(a,ids)
        assert val==parity(order)*prod(pf(a,g) for g in groups)
        if any(s%2 for s in sizes):assert val==0
        cases+=1
# Full clock trace, genuine weights including all static pairs; lengths not microscopic.
nclock=0
for N in (12,19,32,79):
    for L in range(1,N//2):
        for g in (1,2,4,7,10):
            if 2*L+2*g>N:continue
            t=L+g
            assert t-L==g and N-t-L>=g
            lam=[F(1,3),F(1,2),F(1,2),F(5,7)]
            Z=sum(v**N for v in lam)
            D=[[randf() for j in lam] for i in lam]
            direct=sum(x**(N-t-L)*y**(t-L)*D[j][i]**2/Z
                       for i,x in enumerate(lam) for j,y in enumerate(lam))
            scores=[[D[j][i]**2/(x*y)**L for j,y in enumerate(lam)] for i,x in enumerate(lam)]
            terms=[[x**N/Z*(y/x)**t*scores[i][j] for j,y in enumerate(lam)] for i,x in enumerate(lam)]
            assert sum(map(sum,terms))==direct
            mask=[(i,j) for i,x in enumerate(lam) for j,y in enumerate(lam) if x>=y and rng.randrange(2)]
            if mask:
                damp=min((lam[j]/lam[i])**t for i,j in mask)
                s=sum(lam[i]**N/Z*scores[i][j] for i,j in mask)
                assert damp*s<=direct
            nclock+=1
# Weighted row product and covariance convolution on genuine finite metric. W=q^distance.
nmat=0
for n,q in product(range(2,10),(F(3,2),F(2),F(5,4))):
    w=[[q**min(abs(i-j),n-abs(i-j)) for j in range(n)] for i in range(n)]
    def row(A,i):return sum(w[i][j]*A[i][j] for j in range(n))
    for _ in range(12):
        A=[[abs(randf()) for _ in range(n)] for _ in range(n)]
        B=[[abs(randf()) for _ in range(n)] for _ in range(n)]
        c=max(row(A,i) for i in range(n));b=max(row(B,i) for i in range(n))
        AB=[[sum(A[i][j]*B[j][k] for j in range(n)) for k in range(n)] for i in range(n)]
        assert all(row(AB,i)<=c*b for i in range(n))
        V=[[F(rng.randrange(0,9),9)/w[i][j] for j in range(n)] for i in range(n)]
        for x,y in product(range(n),repeat=2):
            v=w[x][y]*sum(AB[x][j]*V[j][y] for j in range(n))
            assert v<=c*b
            nmat+=1
# Frame error and strict lower star scales, K=1 budget, both calendars.
nrate=0
for beta in range(2,91):
    c=F(beta**4);err=3*(6+4*c)+3*(6+36/c**2+24/c)
    assert err<c*c
    assert 1/F(beta**9)*beta**6==1/F(beta**3)
    assert 1/F(beta**9)*beta**8==1/F(beta)
    assert 4+4-8*4==-24 and 6+4-8*4==-22
    nrate+=1
print(f"PASS {cases} component Pfaffians, {nclock} grown slab clocks, {nmat} weighted convolution bounds, {nrate} exact rate checks")
nmid=0
for n in range(2,12):
    for _ in range(18):
        s=[F(rng.randrange(1,8),rng.randrange(1,8)) for _ in range(n)]
        Z=sum(t*t for t in s)
        B=[[randf() for i in range(n)] for j in range(n)]
        c=max([sum(v*v for v in row) for row in B]+
              [sum(B[j][i]**2 for j in range(n)) for i in range(n)])
        mid=sum(s[i]*s[j]/Z*B[i][j]**2 for i,j in product(range(n),repeat=2))
        assert mid<=c
        nmid+=1
print(f"PASS {nmid} rational all-gap midpoint spectator row/column bounds")
