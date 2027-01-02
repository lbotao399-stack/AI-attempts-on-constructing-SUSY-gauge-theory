"""Exact finite union/forest marking and grouping counts, not physical law."""
from random import Random
from fractions import Fraction as F
from collections import deque
r=Random(20270102)
for _ in range(180):
    n=r.randrange(2,30); roots=set(r.sample(range(n),r.randrange(1,n)))
    edges=[set() for j in range(n)]
    for i in range(1,n):
      j=r.randrange(i);edges[i].add(j);edges[j].add(i)
    for _ in range(n):
      i,j=r.randrange(n),r.randrange(n)
      if i!=j:edges[i].add(j);edges[j].add(i)
    # fixed multisource distance/predecessor directed forest
    dist={i:0 for i in roots}; Q=deque(sorted(roots))
    while Q:
      x=Q.popleft()
      for v in sorted(edges[x]):
       if v not in dist:dist[v]=dist[x]+1;Q.append(v)
    par={v:min(u for u in edges[v] if dist[u]==dist[v]-1) for v in range(n) if v not in roots}
    def root(v):
      while v in par:v=par[v]
      return v
    assert len(par)==n-len(roots)
    assert all(root(v) in roots for v in range(n))
    # exact log restore inclusion-exclusion; each label hitting many roots once
    groups=[set(r.sample(range(13),r.randrange(1,5))) for g in roots]
    S=set.union(*groups);K=set(r.sample(range(13),3))
    L=[(set(r.sample(range(13),r.randrange(1,6))),F(r.randrange(-5,6),7)) for j in range(15)]
    assert sum(w for X,w in L if X&(S|K))==sum(w for X,w in L if X&K)+sum(w for X,w in L if X&S and not X&K)
for K in range(1,20):
    m=2**K
    assert sum(m//2**k for k in range(K+1))<2*m
print("PASS 180 exact fixed multisource forests and union restore ledgers; hierarchical total count")
