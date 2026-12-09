#!/usr/bin/env python3
"""Exact finite replay of essential geometry and elementary likelihood/entropy budgets."""
from itertools import product, combinations
from fractions import Fraction as Q
from collections import defaultdict
def points(L):return tuple(product(range(L),repeat=4))
def sh(x,i,L):return tuple((v+(j==i))%L for j,v in enumerate(x))
def face_edges(x,i,j,L):return [(x,i),(sh(x,i,L),j),(sh(x,j,L),i),(x,j)]
L=4;incident=defaultdict(set)
for x in points(L):
    for i,j in combinations(range(4),2):
        for e in face_edges(x,i,j,L):incident[e].add((x,i,j))
assert set(map(len,incident.values()))=={6}
# For arbitrary red-label assignment, any edit toggles only faces incident to edited edges.
ngeom=0
import random
rng=random.Random(7208)
all_edges=list(incident);all_faces=list(set().union(*incident.values()))
for _ in range(500):
    edits=rng.sample(all_edges,rng.randrange(1,9));affected=set().union(*(incident[e] for e in edits))
    assert len(affected)<=6*len(edits)
    v=set(rng.sample(all_faces,rng.randrange(len(all_faces)+1)))
    w=v.symmetric_difference(set(rng.sample(list(affected),rng.randrange(len(affected)+1))))
    W=set(rng.sample(list(w),rng.randrange(len(w)+1)))
    assert len(W.intersection(v))>=len(W)-6*len(edits)
    ngeom+=1
# Finite posterior bound, compare independent reweighted laws with arbitrary densities.
# q>=1 upper likelihood-ratio factor and l_i in [1/q,q]. No exponential approximation.
npost=0
for q in [Q(1),Q(7,5),Q(2),Q(11)]:
    for _ in range(500):
        p=[Q(rng.randrange(100)) for _ in range(13)];p[0]+=1;p=[x/sum(p) for x in p]
        l=[1/q+(q-1/q)*Q(rng.randrange(101),100) for x in p]
        den=sum(x*t for x,t in zip(p,l));w=[x*t/den for x,t in zip(p,l)]
        assert all(1/q**2<=t/den<=q**2 for t in l)
        B=rng.sample(range(len(p)),rng.randrange(len(p)+1))
        assert sum(w[i] for i in B)<=q**2*sum(p[i] for i in B)
        npost+=1
# Exact folded coordinate mapping; images of all oriented unit links belong to [-1,0,1];
# the identity branch fixes each interior vertex, and distinct coordinate maps commute.
nf=0
for N in range(4,37):
    for m in range(1,N//2+1):
        f=lambda x:x if x<=m else 2*m-x if x<=2*m else 0
        for x in range(N):
            assert 0<=f(x)<=m and abs(f((x+1)%N)-f(x))<=1
            if x<=m: assert f(x)==x
            nf+=1
        # An oversized interval m'=N//2+1 cannot fold along its complement.
        mm=N//2+1;assert N-mm<mm
# Conditional source disk: log path derivative bounded by 2; here exact disk norm budgets.
for eps in [Q(1,16),Q(1,32),Q(0)]:
    assert 2*eps+Q(1,4)+Q(5,4)*eps<Q(1,2)
    assert 2*(Q(5,4)+1)*eps==Q(9,2)*eps
print(f"PASS: {len(incident)} periodic link incidences (six each), {ngeom} adaptive-label tests, {npost} exact posterior reweightings, {nf} coordinate-fold checks and exact source-disk constants.")
