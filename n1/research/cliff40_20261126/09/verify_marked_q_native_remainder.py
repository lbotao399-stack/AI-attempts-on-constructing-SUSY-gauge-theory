#!/usr/bin/env python3
"""Exact finite controls for a native marked Q polynomial and its positive bills.
No physical law simulation or full native Lean proof is claimed."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations, product, permutations
from random import Random
rng=Random(1432202)

def add(*ps):
    o=defaultdict(F)
    for p in ps:
        for k,c in p.items():o[k]+=c
    return {k:c for k,c in o.items() if c}
def mul(p,q):
    o=defaultdict(F)
    for a,x in p.items():
        for b,y in q.items():
            if a&b:continue
            sign=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            o[a|b]+=sign*x*y
    return {k:c for k,c in o.items() if c}
one={0:F(1)};theta={1:F(1)}
for _ in range(800):
    n=rng.randrange(1,10);cs=[]
    for i in range(n):
        # Any odd polynomial, including overlapping physical source slots.
        C=add(*({mask:F(rng.randrange(-3,4),rng.randrange(1,5))} for mask in [2*(rng.randrange(128)|1) for j in range(10)] if mask.bit_count()%2))
        cs.append(C)
    ws=[mul(theta,C) for C in cs]
    for a,b in combinations(ws,2):assert mul(a,b)=={}
    P=one
    for w in ws:P=mul(P,add(one,w))
    assert P==add(one,*ws)

# One genuine alarm exponent; real coordinate sets are exact unions.
for _ in range(1800):
    n,N=rng.randrange(1,10),rng.randrange(15)
    old={rng.randrange(40) for _ in range(rng.randrange(20))}
    rs=[{rng.randrange(40) for _ in range(rng.randrange(N+1))} for i in range(n)]
    T=set(old).union(*rs);c=F(rng.randrange(2,9),2)
    assert len(T)<=len(old)+N*n and c**len(T)<=c**len(old)*(c**N)**n
    x=F(rng.randrange(50),rng.randrange(1,8));assert 1+n*x<=(1+x)**n
    G=F(rng.randrange(100),rng.randrange(1,8));eta=F(rng.randrange(1,20),rng.randrange(1,8));tau=min(F(1),eta/(1+G))
    assert 0<tau<=1 and tau*G<=eta and 1/tau<=1+(1+G)/eta

# Actual periodic seed-halo combinatorics, small scale surrogate of
# original typed share incidence; do not infer the actual October halo.
def dist(a,b,L):return max(min((x-y)%L,(y-x)%L) for x,y in zip(a,b))
def ball(a,r,L):return {b for b in product(range(L),repeat=2) if dist(a,b,L)<=r}
geo=0
for _ in range(120):
    L=rng.randrange(6,18);near=rng.randrange(0,3);R=rng.randrange(0,3);halo=near+R+1
    sites=list(product(range(L),repeat=2)); seeds=[rng.choice(sites) for i in range(rng.randrange(1,8))] # typed repetitions allowed
    pieces=[ball(a,halo,L) for a in seeds]; groups=[{i} for i in range(len(seeds))]
    changed=True
    while changed:
        changed=False
        for i,j in combinations(range(len(groups)),2):
            if set().union(*(pieces[k] for k in groups[i]))&set().union(*(pieces[k] for k in groups[j])):
                groups[i]|=groups[j];groups.pop(j);changed=True;break
    owner={k:g for g,S in enumerate(groups) for k in S};assigned=defaultdict(int)
    for point in sites:
        W=[k for k,a in enumerate(seeds) if dist(point,a,L)<=near]
        if not W:continue
        Y=ball(point,R,L);assert all(Y<=pieces[k] for k in W)
        assert len({owner[k] for k in W})==1
        assigned[min(W)]+=1;geo+=1
    assert all(n<=(2*near+1)**2 for n in assigned.values())

# Exact weighted Gram permanent for mixed distinct scalar/odd label
# subsets with repeated coordinate positions; expansion by actual slots
# is valid independently of the parity of those labels.
def perm(M):
    n=len(M)
    return sum(prodq(M[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def prodq(xs):
    v=F(1)
    for x in xs:v*=x
    return v
hermite=0
for _ in range(300):
    n=3;R=[[F(rng.randrange(-3,4),4)for j in range(n)]for i in range(n)]
    D=[[sum(R[i][k]*R[j][k]for k in range(n)) for j in range(n)]for i in range(n)]
    W=[F(rng.randrange(1,5))for i in range(n)]
    M=max(sum(W[i]*abs(D[i][j])*W[j]for j in range(n))for i in range(n))
    ids=[rng.randrange(n)for i in range(rng.randrange(1,6))];N=max(ids.count(i)for i in range(n))
    for mask in range(1<<len(ids)):
        S=[i for j,i in enumerate(ids)if mask>>j&1];G=[[D[i][j]for j in S]for i in S]
        p=perm(G);upper=(N*M)**len(S)/prodq(W[i]**2 for i in S)
        assert 0<=p<=upper;hermite+=1

# Two independently paid root reserves; actual finite one-mark connected
# sets and one added native support can only increase the rooted count
# within their stated incidence. The final denominator comparison exact.
for _ in range(1200):
    G=F(rng.randrange(50),rng.randrange(1,8));L=F(rng.randrange(1,20),rng.randrange(1,5))
    q1,q2=[F(rng.randrange(9),10)for i in range(2)]
    b=G/(1-q1)**2*F(rng.randrange(0,11),10);bar=L*b*F(rng.randrange(0,11),10)
    hit=bar/(1-q2)**2*F(rng.randrange(0,11),10)
    assert hit<=L*G/((1-q1)**2*(1-q2)**2)
print(f'PASS shared exterior theta 800, packet/real-read/radius 1800, periodic typed witnesses {geo}, mixed projected Hermite subsets {hermite}, two-stage root 1200')
