#!/usr/bin/env python3
"""Root's independent exact tests of referee's randomized separator projection refinement."""
from fractions import Fraction as F
from random import Random
from math import comb
from collections import defaultdict
rng=Random(812151)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def scale(x,c):return tuple(c*a for a in x)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def av(a): return tuple(sum(x)/F(len(a)) for x in zip(*a))
def cov(a): return tuple(tuple(sum(x[i]*x[j] for x in a)/F(len(a)) for j in range(len(a[0]))) for i in range(len(a[0])))
def mv(A,x): return tuple(dot(a,x) for a in A)
def q(A,x):return dot(x,mv(A,x))
def shift(x,s):return tuple(x[(i-s)%len(x)] for i in range(len(x)))
def proj(x,W):
    return tuple(sum(w[i]*dot(w,x)/dot(w,w) for w in W) for i in range(len(x)))

n=8
W=[]
for start,length in ((0,3),(3,5)):
    for p in (0,1):
        W.append(tuple(F(1 if p==0 else 2*(i-start)-length+1) if start<=i<start+length else F(0) for i in range(n)))
assert all(dot(W[i],W[j])==0 for i in range(len(W)) for j in range(i))
checks=0
for _ in range(35):
    # Actual finite translation invariant law: uniform on cyclic shifts and signs
    # of several rational configurations. Independently random held-layout shift.
    base=[tuple(F(rng.randint(-3,3)) for i in range(n)) for j in range(4)]
    field=[scale(shift(x,k),s) for x in base for k in range(n) for s in (-1,1)]
    C=cov(field)
    preds=[]
    perlayout=[]
    for k in range(n):
        indices=[k,(k+3)%n]
        bins=defaultdict(list)
        for x in field: bins[tuple(x[i] for i in indices)].append(x)
        means={b:av(a) for b,a in bins.items()}
        p=[means[tuple(x[i] for i in indices)] for x in field]
        perlayout.append(cov(p)); preds.extend(p)
    T=cov(preds)
    for i in range(n):
        for j in range(n):
            assert T[i][j]==T[(i+1)%n][(j+1)%n]
            assert T[i][j]==sum(P[i][j] for P in perlayout)/n
            checks+=2
    # Row-sum Gershgorin M bounds both positive operators T<=C.
    M=max(sum(abs(x) for x in row) for row in C)
    for e in ((F(1),)*n,tuple(F((-1)**i) for i in range(n))):
        # Exact real cyclic Fourier characters, no floating arithmetic.
        l=mv(T,e)[0]/e[0]
        assert mv(T,e)==scale(e,l)
        p=proj(e,W); r=sub(e,p)
        assert dot(p,r)==0
        s=dot(r,r)
        loss=q(T,e)-q(T,p)
        assert loss==2*l*s-q(T,r)
        assert -M*s<=loss<=2*M*s
        checks+=4
    for j in range(6):
        v=tuple(F(rng.randint(-5,5)) for _ in range(n))
        assert 0<=q(T,v)<=q(C,v)<=M*dot(v,v)
        checks+=1
assert comb(9,4)==126
assert -2+2*F(1,4)*(5+1)==1
print(f"PASS {checks} independent finite randomized-layout, projection and covariance-order identities; 126 moment budget.")
