#!/usr/bin/env python3
"""Exact rational finite sign sanity check for local Y operator; not physical/source proof."""
from fractions import Fraction as F
from random import Random

def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, F(0)) + v
    return {k: v for k, v in out.items() if v}

def sc(s, p):
    return {k:s*v for k,v in p.items() if s*v}

def mul(p,q):
    r={}
    for i,x in p.items():
        for j,y in q.items():
            if i&j: continue
            k=i|j
            inv=sum((j & ((1<<a)-1)).bit_count() for a in range(i.bit_length()) if i>>a&1)
            r[k]=r.get(k,F(0))+(-1 if inv%2 else 1)*x*y
    return {k:v for k,v in r.items() if v}

def d(i,p):
    return {k^(1<<i):(-1 if (k&((1<<i)-1)).bit_count()%2 else 1)*v
            for k,v in p.items() if k>>i&1}

def mm(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def ma(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def neg(a): return [[-x for x in r] for r in a]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def skew(n,r):
    a=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            a[i][j]=F(r.randrange(-4,5),r.randrange(1,5)); a[j][i]=-a[i][j]
    return a

def quad(a): return {(1<<i)|(1<<j):a[i][j] for i in range(len(a)) for j in range(i+1,len(a)) if a[i][j]}

def exponential(q,n):
    term={0:F(1)}; out=term
    for k in range(1,n//2+1):
        term=sc(F(1,k),mul(term,q)); out=add(out,term)
    return out

def Y(i,B,p):
    return add(mul({1<<i:F(1)},p),*(sc(B[i][j],d(j,p)) for j in range(len(B))))

def L(N,B,p):
    n=len(B)
    return add(*(sc(-N[i][j],Y(i,B,Y(j,B,p))) for i in range(n) for j in range(i+1,n) if N[i][j]))

checks=0
for n in (2,4,6):
    for seed in range(12):
        r=Random(100*n+seed)
        C,B,N,N2=(skew(n,r) for _ in range(4))
        z=exponential(quad(C),n)
        scalar=F(1,2)*tr(mm(ma(B,mm(mm(B,C),B)),N))
        dc=neg(mm(mm(ma(eye(n),mm(C,B)),N),ma(eye(n),mm(B,C))))
        target=mul(add({0:scalar},quad(dc)),z)
        assert L(N,B,z)==target,(n,seed)
        checks+=1
        assert L(N,B,L(N2,B,z))==L(N2,B,L(N,B,z))
        checks+=1
        # Check the odd anticommutator on every basis word, not only Gaussian.
        for mask in range(1<<n):
            p={mask:F(1)}
            for i in range(n):
                for j in range(n):
                    assert add(Y(i,B,Y(j,B,p)),Y(j,B,Y(i,B,p)))=={}
                    checks+=1
print(f"Exact rational checks: {checks}; all passed.")
print("Finite algebra sign check only; no physical/profile/RG assumption discharged.")
