"""Exact centered native seed-code and halo geometry checks.
The combinatorial covering walk produces actual selected component
sets, not an independently provided injectivity roster. Small finite
examples only; mathematical/native proofs are separate.
"""
from itertools import product
from fractions import Fraction
import random
from collections import deque

def step(x,i,n):
    return tuple((v+int(j==i))%n for j,v in enumerate(x))
def parent(x,L,m):return tuple(((v+(L-1)//2)//L)%m for v in x)
def residue(x,L):return tuple((v+(L-1)//2)%L for v in x)
def dist(x,y,m):return max(min((a-b)%m,(b-a)%m) for a,b in zip(x,y))
def possible(L,m):
    n=L*m
    for x in product(range(n),repeat=4):
        for i,j in product(range(4),repeat=2):
            yield (0,x,i,j)
    for x in product(range(m),repeat=4):
        for i in range(4):yield (1,x,i)
    for x in product(range(m),repeat=4):yield (2,x)
def code(s,L,m):
    if s[0]==0:return (parent(s[1],L,m),0,residue(s[1],L),s[2],s[3])
    return (s[1],s[0],*s[2:])
def incident(s,L,m):
    if s[0]==0:
        x,i,j=s[1:];n=L*m
        return {parent(t,L,m) for t in [x,step(x,i,n),step(x,j,n),step(step(x,i,n),j,n)]}
    if s[0]==1:return {s[1],step(s[1],s[2],m)}
    return {s[1]}
def halo(s,L,m,h):
    return {x for x in product(range(m),repeat=4) if any(dist(x,y,m)<=h for y in incident(s,L,m))}
def cover_walk(S,root,adj):
    parent={root:None};q=deque([root]);children={s:[] for s in S}
    while q:
        a=q.popleft()
        for b in sorted(adj[a]&S):
            if b not in parent:
                parent[b]=a;children[a].append(b);q.append(b)
    assert set(parent)==S
    out=[root]
    def dfs(a):
        for b in children[a]:
            out.append(b);dfs(b);out.append(a)
    dfs(root)
    assert len(out)==2*len(S)-1 and set(out)==S
    assert all(b in adj[a] for a,b in zip(out,out[1:]))
    return tuple(out)

rng=random.Random(851)
labels=profiles=owners=0
for L,m in [(1,1),(1,2),(2,2),(3,2),(1,3),(2,3)]:
    allS=list(possible(L,m))
    seen=set()
    for s in allS:
        c=code(s,L,m)
        assert c not in seen;seen.add(c)
        assert all(dist(c[0],y,m)<=2 for y in incident(s,L,m))
        labels+=1
    for h in [0,1,2]:
        for _ in range(8):
            S=set(rng.sample(allS,min(11,len(allS))))
            H={s:halo(s,L,m,h) for s in S}
            adj={s:{t for t in S if t!=s and H[s]&H[t]} for s in S}
            assert all(dist(code(s,L,m)[0],x,m)<=h+2 for s in S for x in H[s])
            assert all(dist(code(s,L,m)[0],code(t,L,m)[0],m)<=2*h+4
                       for s in S for t in adj[s])
            rem=set(S)
            while rem:
                a=min(rem);comp={a};q=[a]
                while q:
                    b=q.pop()
                    for c in adj[b]-comp:comp.add(c);q.append(c)
                rem-=comp
                hit=set().union(*(H[s] for s in comp))
                for x in hit:
                    root=min(s for s in comp if x in H[s])
                    walk=cover_walk(comp,root,adj)
                    assert set(walk)==comp and walk[0]==root
                owners+=1
            profiles+=1
print("Exact native stored-label code and incidence cases:",labels)
print("Chosen profile cases:",profiles,"actual halo connected owners:",owners)
print("PASS all finite checks; no native proof or broad gate inferred.")
