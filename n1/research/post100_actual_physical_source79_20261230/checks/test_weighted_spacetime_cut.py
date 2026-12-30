"""Exact finite graph analogue of weighted spatial cut + zero temporal coherence."""
from fractions import Fraction as Q
from random import Random
from heapq import heappush, heappop
rng=Random(79079)
for trial in range(500):
    sizes=[64,32,16,8]
    nodes=[(j,k) for j,n in enumerate(sizes) for k in range(n)]
    a={v:[] for v in nodes}
    hsp={}
    def edge(v,w,c):
        a[v].append((w,c));a[w].append((v,c))
    t=Q(1,20);K=rng.randrange(2,9)
    for j,n in enumerate(sizes):
        for k in range(n):
            v=(j,k);w=(j,(k+1)%n)
            h=t*rng.randrange(0,21);length=t/(t+h);edge(v,w,length);hsp[(v,w)]=h
    obs=[]
    for j,n in enumerate(sizes[1:],1):
        O={k for k in range(n) if rng.randrange(4)==0}
        for k in O:edge((j,k),(j-1,2*k+1),Q(0))
        obs.append(O)
    source=rng.sample(nodes,rng.randrange(1,5))
    dist={v:None for v in nodes};heap=[]
    for v in source:dist[v]=Q(0);heappush(heap,(Q(0),v))
    while heap:
        d,v=heappop(heap)
        if d!=dist[v]:continue
        for w,c in a[v]:
            d2=d+c
            if dist[w] is None or d2<dist[w]:dist[w]=d2;heappush(heap,(d2,w))
    chi={v:max(Q(0),1-dist[v]/K) if dist[v] is not None else Q(0) for v in nodes}
    for (v,w),h in hsp.items():
        jump=abs(chi[v]-chi[w])
        assert jump<=t/(t+h)/K
        assert jump*h*h<=min(h*h,t*h)/K
    # Physical internal-only reference delta'=a*f is in [0,1] and
    # equals the projected predecessor on the true O_cur.
    delta=[[Q(rng.randrange(0,21),20) for _ in range(n)] for n in sizes]
    for j,n in enumerate(sizes[1:],1):
        for k in obs[j-1]:
            delta[j][k]=delta[j-1][2*k+1]
            assert chi[j,k]==chi[j-1,2*k+1]
        for k in range(n):
            G=delta[j][k]-delta[j-1][2*k+1]
            H=chi[j,k]*delta[j][k]-chi[j-1,2*k+1]*delta[j-1][2*k+1]
            X=(1-chi[j,k])*delta[j][k]-(1-chi[j-1,2*k+1])*delta[j-1][2*k+1]
            assert G==H+X and abs(H)<=1
            if k in obs[j-1]:assert H==G==X==0
print("PASS 500 rational weighted spacetime cuts and exact zero-edge signed residual identities.")
print("No true gauge-field graph realization, source measure, or hard rank coverage tested.")
