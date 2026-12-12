#!/usr/bin/env python3
"""Exact F4 conflict and conditional-projection fixtures for R168 audit."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, combinations

D = range(4)
MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))

def col(e):
    x,i=e
    T=0
    for k in D:
        if x[k]&1:
            T^=k
    return T ^ MUL[2^(sum(x)&1)][i]

ng=0
ndeg=0
ntrim=0
for n in (4,6,8):
    def step(x,i):
        p=list(x);p[i]=(p[i]+1)%n;return tuple(p)
    inc=defaultdict(list)
    for x in product(range(n),repeat=4):
        for i,j in combinations(D,2):
            P=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            assert sorted(map(col,P))==list(D)
            for e in P: inc[e].append(P)
    for s,c in product(D, repeat=2):
        if s==c: continue
        B=[e for e in sorted(inc) if col(e)==c]
        adj={e:set() for e in B}
        for u,F in inc.items():
            if col(u)!=s: continue
            nbrs=[v for P in F for v in P if col(v)==c]
            assert len(nbrs)==len(set(nbrs))==6
            for u,v in combinations(nbrs,2):
                adj[u].add(v);adj[v].add(u)
        assert max(map(len,adj.values()))<=30
        greedy={}
        for e in B:
            forbidden={greedy[v] for v in adj[e] if v in greedy}
            greedy[e]=next(k for k in range(31) if k not in forbidden)
        for stride in (1,2,3):
            kept={u for ii,u in enumerate(sorted(inc))
                  if col(u)==s and ii%stride==0}
            for u in kept:
                group=[greedy[v] for P in inc[u] for v in P if col(v)==c]
                assert len(group)==len(set(group))==6
                ntrim+=1
        ng+=1;ndeg+=len(B)

# True, nonproduct four-bit joint probability. Y is the first bit,
# G(Y)={1,3} or {2}; the strong flag depends on a genuinely held bit.
states=list(product((0,1),repeat=4))
def g(x): return (1,3) if x[0] else (2,)
def h(x):
    return tuple(x[i] if i not in g(x) else -1 for i in range(4))
def smooth(x): return x[2]==0 if x[0] else x[3]==0
pi0={x:1+(sum((i+1)*v for i,v in enumerate(x))%7)+4*x[1]*x[2]*x[3]
     for x in states}
z=sum(pi0.values());pi={x:Q(pi0[x],z) for x in states}
m=defaultdict(Q)
for x in states: m[h(x)]+=pi[x]
def pg(x,y): return pi[y]/m[h(x)] if h(x)==h(y) else Q(0)
def k(x,y):
    if h(x)!=h(y): return Q(0)
    return Q(1,2)*(int(x==y)+pg(x,y)) if smooth(x) else pg(x,y)
for x,y in product(states,repeat=2):
    assert h(x)!=h(y) or smooth(x)==smooth(y)
    assert pi[x]*k(x,y)==pi[y]*k(y,x)
    assert sum(pg(x,w)*k(w,y) for w in states)==pg(x,y)
    assert sum(pg(x,w)*pg(w,y) for w in states)==pg(x,y)
for x in states:
    assert sum(k(x,y) for y in states)==1
    assert sum(pi[y]*k(y,x) for y in states)==pi[x]
print(f"R168 independent exact adaptive audit: {ng} F4 conflict instances "
      f"({ndeg} vertex degree bounds), {ntrim} trimmed stars and 256 held-projection/fallback identities PASS")
