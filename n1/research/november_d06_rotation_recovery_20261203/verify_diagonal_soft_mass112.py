#!/usr/bin/env python3
"""Exact positive transverse spectral mass / Fejer finite torus checks."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(1123)
N=6
cos=[Q(1),Q(1,2),Q(-1,2),Q(-1),Q(-1,2),Q(1,2)]
def dist(x): return min(x,N-x)
def inv(f): return [sum(f[p]*cos[p*z%N] for p in range(N))/N for z in range(N)]
def a1(l,z): return Q(max(l-dist(z),0),l*l)
def K1(l,p):return sum(a1(l,z)*cos[z*p%N] for z in range(N))
grid=list(product(range(N),repeat=3))
soft=[p for p in grid if max(map(dist,p))<=1]
def mul(a):
    v=Q(1)
    for b in a:v*=b
    return v
frames=0
for l in (2,3):
    a={z:mul(a1(l,t) for t in z) for z in grid}
    K={p:mul(K1(l,t) for t in p) for p in grid}
    assert sum(a.values())==1 and max(a.values())==Q(1,l**3)
    assert min(K.values())>=0 and K[(0,0,0)]==1
    for p in grid:
        assert K[p]==sum(a[z]*mul(cos[x*y%N] for x,y in zip(p,z)) for z in grid)
    c0=min(K[p] for p in soft)
    assert c0>0
    for _ in range(16):
        modes=[]
        for k in range(3):
            f=[]
            for j in range(3):
                v=[Q(rng.randint(0,9),rng.randint(1,5)) for t in range(4)]
                f.append([v[dist(t)] for t in range(N)])
            modes.append((Q(rng.randint(1,5),3),f,[inv(x) for x in f]))
        G={p:sum(w*mul(f[j][p[j]] for j in range(3)) for w,f,v in modes) for p in grid}
        C={z:sum(w*mul(v[j][z[j]] for j in range(3)) for w,f,v in modes) for z in grid}
        direct=sum(K[p]*G[p] for p in grid)/N**3
        cov=sum(a[z]*C[z] for z in grid)
        assert direct==cov
        softmass=sum(G[p] for p in soft)/N**3
        assert c0*softmass<=cov
        # Finite point budget split: local decaying envelope and additive floor.
        free={z:Q(1,(1+max(map(dist,z)))**8) for z in grid}
        err=max(Q(0),max(abs(C[z])-free[z] for z in grid))
        assert cov<=Q(1,l**3)*sum(free.values())+err
        frames+=1

# A small concentrated positive spectral mass can saturate the additive floor.
# It is a generic comparator, not the actual stress; no a-power follows.
for eps in (Q(1,10),Q(1,100)):
    G={p:(N**3*eps if p==(0,0,0) else Q(0)) for p in grid}
    assert sum(G[p] for p in soft)/N**3==eps
    assert all(sum(G[p]*mul(cos[x*y%N] for x,y in zip(p,z)) for p in grid)/N**3==eps
               for z in grid)
print(f"PASS: {frames} exact 3D positive spectra, 432 Fejer grid expansions, covariance weighted floors and soft-volume controls")
