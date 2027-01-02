#!/usr/bin/env python3
"""Finite structural diagnostic of literal MID graph/region hybrid.
Symbolic stored values; no cancellations or numerical nonzero tests.
The native source proof is separate.
"""
from itertools import product
from random import Random
rng=Random(20270102)
count=0
for n in (1,2,3,4,5):
    sites=list(product(range(n),repeat=4))
    links=[(x,i) for x in sites for i in range(4)]
    def adv(x,i):
        return tuple((a+(j==i))%n for j,a in enumerate(x))
    def endpoints(e):
        x,i=e
        return {x,adv(x,i)}
    def face(x,i,j):
        return ((x,i),(adv(x,i),j),(x,j),(adv(x,j),i))
    faces=[face(x,i,j) for x in sites for i in range(4) for j in range(4)]
    for trial in range(16):
        C={e for e in links if rng.randrange(5) <= trial%5}
        parent={e:e for e in C}
        def find(e):
            while parent[e]!=e:
                parent[e]=parent[parent[e]]
                e=parent[e]
            return e
        def union(a,b):
            a,b=find(a),find(b)
            if a!=b: parent[max(a,b)]=min(a,b)
        ep={x:[] for x in sites}
        for e in C:
            for x in endpoints(e): ep[x].append(e)
        for group in list(ep.values())+[[e for e in f if e in C] for f in faces]:
            if group:
                for e in group[1:]: union(group[0],e)
        reps=sorted({find(e) for e in C}); rng.shuffle(reps)
        rank={r:i for i,r in enumerate(reps)}
        def field(e,stage):
            return ('V',e) if e in C and rank[find(e)]<stage else ('X',e)
        def V(e): return (('V' if e in C else 'X'),e)
        for f in faces:
            occupied=[e for e in f if e in C]
            assert len({find(e) for e in occupied})<=1
            test_stages={0,len(reps)}
            if occupied:
                j=rank[find(occupied[0])]
                test_stages|={j,j+1}
            for st in test_stages:
                actual=tuple(field(e,st) for e in f)
                assert actual in (tuple(('X',e) for e in f),tuple(V(e) for e in f))
                count+=1
        for e in C:
            j=rank[find(e)]
            assert field(e,j)!=field(e,j+1)
            if j>0: assert field(e,j-1)==field(e,j)
            if j+1<len(reps): assert field(e,j+1)==field(e,j+2)
print(f"PASS {count} exact symbolic face/prefix checks")
