#!/usr/bin/env python3
"""Finite exact DFT controls for the shifted negative-separated clock bound."""
from fractions import Fraction as Q
from itertools import product
from random import Random

cos = {4: list(map(Q,[1,0,-1,0])),
       6: [Q(1),Q(1,2),Q(-1,2),Q(-1),Q(-1,2),Q(1,2)]}
rng = Random(112)

def dft(c):
    n=len(c)
    assert all(c[t]==c[(-t)%n] for t in range(n))
    return [sum((c[t]*cos[n][(t*u)%n] for t in range(n)),Q(0)) for u in range(n)]

def inv(f):
    return [x/len(f) for x in dft(f)]

def fixture(n,d):
    c=[Q(0)]*n
    for t in range(1,n//2+1):
        v=Q(rng.randint(-7,7),rng.randint(1,9))
        if d<=t<=n-d: v=-abs(v)
        c[t]=c[-t]=v
    raw=dft(c)
    c[0]=-min(raw)+Q(rng.randint(0,4),5)
    f=dft(c)
    assert min(f)>=0 and inv(f)==c
    return c,f

def check(n,d,c,f):
    assert min(f)>=0 and all(c[t]<=0 for t in range(d,n-d+1))
    assert sum(f)/n==c[0]
    assert all(abs(x)<=c[0] for x in c)
    short=[t for t in range(n) if t<d or t>n-d]
    long=[t for t in range(d,n-d+1)]
    assert len(short)==2*d-1
    assert sum(abs(c[t]) for t in long)<=sum(c[t] for t in short)
    assert max(f)<=2*(2*d-1)*c[0]
    m=Q(rng.randint(0,10),3)
    h=[a-m for a in f]
    assert inv(h)[1:]==c[1:] and min(h)>=-m
    for mask in range(1<<n):
        s=[i for i in range(n) if mask&(1<<i)]
        assert sum(f[i] for i in s)<=len(s)*2*(2*d-1)*sum(f)/n
    return 1<<n

frames=counts=0
fs=[]
for n,d in [(4,1),(6,1),(6,2)]:
    for _ in range(96):
        c,f=fixture(n,d)
        counts+=check(n,d,c,f)
        frames+=1
        if n==6 and d==2: fs.append(f)
    # A centered constant thermal static coefficient may only be nonpositive
    c=[Q(-1)]*n;c[0]=n
    f=dft(c); counts+=check(n,d,c,f);frames+=1

axes=0
for i in range(0,len(fs)-1,2):
    f,g=fs[i:i+2]
    p=[[x*y for y in g] for x in f]
    v=sum(map(sum,p))/36
    assert all(x<=36*v for row in p for x in row) # 2(2d-1)=6 twice
    for s,t in product(range(1,7),repeat=2):
        u=sum(p[i][j] for i in range(s) for j in range(t))
        assert u<=36*s*t*v
        axes+=1

# Nonnegative Fourier alone cannot imply the odd-axis bound: periodic
# positive static tail (e.g. a completely coherent even field) peaks at zero.
for n in (4,6):
    c=[Q(1)]*n
    f=dft(c)
    assert f==[Q(n)]+[Q(0)]*(n-1)
    assert max(f)>2*sum(f)/n
print(f"PASS: {frames} exact signed/shifted cyclic DFT frames, {counts} subset budgets, {axes} two-axis rectangle sums; even-static concentration control")
