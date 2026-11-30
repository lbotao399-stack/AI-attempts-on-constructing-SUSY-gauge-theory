#!/usr/bin/env python3
"""Exact finite deterministic support/row-root and grouped nilpotent algebra controls."""
from itertools import product
from fractions import Fraction as F
from random import Random
from collections import defaultdict
rng=Random(1432701)

def delta(a,b,n):
    t=(b-a)%n
    return t if 2*t<=n else t-n

def path(a,b,N,order):
    D=[delta(x,y,n) for x,y,n in zip(a,b,N)]
    x=list(a); P=[tuple(x)]
    for k in order:
        for _ in range(abs(D[k])):
            x[k]+=1 if D[k]>0 else -1;P.append(tuple(x))
    assert tuple(z%n for z,n in zip(x,N))==b
    return P,D

def sep(a,b,N):return max(abs(delta(x,y,n)) for x,y,n in zip(a,b,N))
mid=0
for _ in range(2500):
    B=rng.randrange(6,80); N=[rng.randrange(2,180) for i in range(4)]
    a=tuple(rng.randrange(n) for n in N); b=tuple((a[i]+rng.randrange(-B-6,B+7))%N[i] for i in range(4))
    P,D=path(a,b,N,rng.sample(range(4),4)); d=max(map(abs,D)); assert d<=B+6
    midpt=tuple((a[i]+min(0,D[i])+abs(D[i])//2)%N[i] for i in range(4))
    assert len(P)<=4*d+1
    assert max(sep(tuple(z%n for z,n in zip(p,N)),midpt,N) for p in P)<=B
    assert all(sep(a,tuple(z%n for z,n in zip(p,N)),N)<=d for p in P)
    mid+=1
shell=0
for _ in range(150):
    N=[rng.randrange(2,10) for i in range(4)]; a=tuple(rng.randrange(n) for n in N); counts=defaultdict(int)
    for b in product(*(range(n) for n in N)):counts[sep(a,b,N)]+=1
    for d,c in counts.items():
        assert c<=(1 if not d else 64*d**3+16*d)
        if d:assert (2*d+1)**4-(2*d-1)**4==64*d**3+16*d
        shell+=1

# Root incidence with synthetic exponentially-decaying rational coefficient
# envelopes on actual periodic paths; this is not the physical K_com.
rootcases=0
for _ in range(15):
    N=[rng.randrange(2,5) for i in range(4)]; pts=list(product(*(range(n) for n in N)))
    q=F(rng.randrange(1,5),5); roots=[rng.choice(pts) for i in range(4)]
    B=6; sums=dict.fromkeys(roots,F(0)); row=defaultdict(F); maxd=max(n//2 for n in N)
    for a in pts:
        for b in pts:
            P,D=path(a,b,N,[0,1,2,3]); d=max(map(abs,D)); price=q**max(0,d-4)
            row[a]+=price
            S={tuple(z%n for z,n in zip(p,N)) for p in P}
            for o in sums:
                if o in S:sums[o]+=price
    sb=sum((1 if d==0 else 64*d**3+16*d)*q**max(0,d-4) for d in range(maxd+1))
    tb=sum((2*d+1)**4*(1 if d==0 else 64*d**3+16*d)*q**max(0,d-4) for d in range(maxd+1))
    assert all(v<=sb for v in row.values()) and all(v<=tb for v in sums.values());rootcases+=len(sums)

# Exact exterior algebra on six zeta tags; each K entry degree two,
# arbitrary positive coefficients and signs, matrix dimension 3.
zero={}; one={0:F(1)}
def add(*ps):
    o=defaultdict(F)
    for p in ps:
        for k,v in p.items():o[k]+=v
    return {k:v for k,v in o.items() if v}
def scale(p,a):return {k:v*a for k,v in p.items() if v*a}
def mul(p,q):
    o=defaultdict(F)
    for a,x in p.items():
        for b,y in q.items():
            if a&b:continue
            s=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            o[a|b]+=s*x*y
    return {k:v for k,v in o.items() if v}
def ident(n):return [[one if i==j else zero for j in range(n)] for i in range(n)]
def mz(n):return [[zero]*n for _ in range(n)]
def ma(A,B):return [[add(a,b) for a,b in zip(ar,br)] for ar,br in zip(A,B)]
def ms(A,a):return [[scale(p,a) for p in row] for row in A]
def mm(A,B):return [[add(*(mul(a,b) for a,b in zip(row,col))) for col in zip(*B)] for row in A]
def cutoff(A,d):return [[{k:v for k,v in p.items() if k.bit_count()<=d} for p in row] for row in A]
def tr(A):return add(*(row[i] for i,row in enumerate(A)))
def mp(A,k):
    P=ident(len(A))
    for _ in range(k):P=mm(P,A)
    return P
alg=0
for _ in range(120):
    N=3; masks=[x for x in range(64) if x.bit_count()==2]
    K=[[{rng.choice(masks):F(rng.randrange(-4,5),rng.randrange(1,5))} if i!=j else {} for j in range(N)] for i in range(N)]
    A=ms(K,-1); assert mp(A,4)==mz(N)
    powers=[mp(A,k) for k in range(4)]; inv=ident(N)
    for P in powers[1:]:inv=ma(inv,P)
    assert mm(ma(ident(N),K),inv)==ident(N)
    L=add(*(scale(tr(powers[k]),-F(1,k)) for k in range(1,4)))
    for m in range(4):
        inv_m=ident(N)
        for P in powers[1:m+1]:inv_m=ma(inv_m,P)
        assert cutoff(inv_m,2*m)==cutoff(inv,2*m)
    for m in (1,2,3,4):
        Q=mp(A,m); R=mz(N)
        for j in range(m):R=ma(R,mp(A,j))
        rec=mz(N); lp=[]
        for n in range(4):
            rec=ma(rec,mm(mp(Q,n),R))
            for j in range(1,m+1):lp.append(scale(tr(mm(mp(Q,n),mp(A,j))),-F(1,n*m+j)))
        assert rec==inv and add(*lp)==L
        alg+=1
# Strictly weaker sufficient gate fixture; fixed shared source factor means
# K^2=0 even though K absolute tagged row can be arbitrarily large.
for a in (F(1),F(10),F(1000)):
    K=[[{}, {3:a}], [{3:a},{}]]; assert mp(K,2)==mz(2)
    assert a>=1

rootgeometric=0
for q in (F(0),F(1,8),F(1,2),F(9,10)):
    for m in range(1,8):
        for j in range(1,m+1):
            for N in range(1,8):
                D=sum(F(n,n*m+j)*q**(n-1) for n in range(1,N+1))
                E=sum(F(1,n*m+j)*q**n for n in range(N+1))
                assert D<=1/(m*(1-q)) and E<=1/(1-q);rootgeometric+=1
print(f'PASS midpoint {mid}, periodic shell {shell}, path-root {rootcases}, exact grouped inverse/log {alg}, grouped gate negatives 3, root denominators {rootgeometric}')
