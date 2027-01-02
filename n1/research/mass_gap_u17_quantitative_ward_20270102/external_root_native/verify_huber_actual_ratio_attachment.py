"""Exact finite geometric external root and literal distinct ratio-subset diagnostics."""
from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(56123)
for _ in range(180):
    n=rng.randrange(1,9); pool=list(range(6))
    supports=[set(rng.sample(pool,rng.randrange(1,4))) for j in range(n)]
    D=set(rng.sample(pool,rng.randrange(1,4)))
    X=[D]+supports;adj=[[i!=j and bool(X[i]&X[j]) for j in range(n+1)] for i in range(n+1)]
    assert all(adj[i+1][j+1]==(i!=j and bool(supports[i]&supports[j])) for i in range(n) for j in range(n))
    seen={0};todo=[0]
    while todo:
        i=todo.pop()
        for j,v in enumerate(adj[i]):
            if v and j not in seen:seen.add(j);todo.append(j)
    assert all(i+1 in seen or not D&supports[i] for i in range(n))
    assert all(not X[i]&X[j] for i in seen for j in range(n+1) if j not in seen)
    # Irrespective of overlapping roots or repeated supports, each
    # physical ratio label appears exactly once in the subset product.
    x=[Q(rng.randrange(1,8),4096) for j in range(n)]
    cover=[Q(rng.randrange(1,4)) for j in range(n)]
    rr=[2*x[j]*cover[j] for j in range(n)] # rational majorants of priced labels
    eps=max(sum(x[j]*cover[j] for j in range(n) if u in supports[j]) for u in pool)
    I=[i for i in range(n) if D&supports[i]]
    assert sum(rr[i] for i in I)<=2*eps*len(D)
    def prodq(v):
        a=Q(1)
        for z in v:a*=z
        return a
    total=sum(prodq(rr[i] for i,b in zip(I,bits) if b) for bits in product((0,1),repeat=len(I)))
    assert total==prodq(1+rr[i] for i in I)
    # lower Taylor approximation to exp(2 eps |D|) suffices here.
    a=2*eps*len(D)
    assert total<=1+a+a*a/2+a*a*a/6+a**4/24
print('PASS 180 exact external-root no-cross/old adjacency and distinct ratio subset bounds')
