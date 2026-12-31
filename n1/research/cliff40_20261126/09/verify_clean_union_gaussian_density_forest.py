#!/usr/bin/env python3
"""Exact finite algebra, not a lattice simulation or full analytic theorem."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial
import random

rng=random.Random(789052)

def add(a,b):
    c=a.copy()
    for m,v in b.items(): c[m]=c.get(m,Q(0))+v
    return {m:v for m,v in c.items() if v}
def gauss_poly(indices,C,groups,edges):
    if not indices:return {(0,)*len(edges):Q(1)}
    a,*tail=indices; out={}
    for q,b in enumerate(tail):
        x=gauss_poly(tail[:q]+tail[q+1:],C,groups,edges)
        edge=tuple(sorted((groups[a],groups[b])))
        ei=edges.index(edge) if edge[0]!=edge[1] else None
        term={}
        for m,v in x.items():
            k=list(m)
            if ei is not None:k[ei]+=1
            term[tuple(k)]=v*C[a][b]
        out=add(out,term)
    return out

def path_forest(n,edge_ids,edges):
    adj=[[] for _ in range(n)]
    for e in edge_ids:
        a,b=edges[e]; adj[a].append((b,e));adj[b].append((a,e))
    paths={}
    for a,b in edges:
        seen={a}; stack=[(a,())]
        while stack:
            v,p=stack.pop()
            if v==b: paths[(a,b)]=p;break
            for w,e in adj[v]:
                if w not in seen:seen.add(w);stack.append((w,p+(e,)))
    return paths

def forests(n,edges):
    for k in range(n):
        for ids in combinations(range(len(edges)),k):
            parent=list(range(n))
            def find(a):
                while parent[a]!=a:a=parent[a]
                return a
            good=True
            for e in ids:
                a,b=map(find,edges[e])
                if a==b:good=False;break
                parent[a]=b
            if good:yield ids

def forest_value(poly,n,edges):
    ans=Q(0)
    for F in forests(n,edges):
        paths=path_forest(n,F,edges)
        for order in permutations(F):
            rank={e:k for k,e in enumerate(order)}
            for m,c in poly.items():
                if any(not m[e] for e in F):continue
                m=list(m)
                for e in F:c*=m[e];m[e]-=1
                exp=[0]*len(F)
                valid=True
                for e,k in enumerate(m):
                    if not k:continue
                    p=paths.get(edges[e])
                    if p is None:valid=False;break
                    # times ascending in order, min is earliest
                    exp[min(rank[q] for q in p)]+=k
                if not valid:continue
                # integral 0<t0<...<tn<1
                accum=0
                for k in exp:accum+=k+1;c/=accum
                ans+=c
    return ans
cnt=0
for n in (2,3,4):
    edges=list(combinations(range(n),2))
    # Each variable is a distinct coordinate. Several coords may share same
    # disjoint overlap group; repeated indices within one group allowed.
    groups=[0,0]+list(range(1,n))
    N=len(groups)
    for _ in range(20):
        C=[[Q(rng.randint(-3,4),11) if i!=j else Q(2) for j in range(N)] for i in range(N)]
        for i in range(N):
            for j in range(i):C[i][j]=C[j][i]
        inds=list(rng.choices(range(N),k=rng.choice((2,4,6,8))))
        p=gauss_poly(inds,C,groups,edges)
        assert forest_value(p,n,edges)==sum(p.values())
        cnt+=1
# additional arbitrary monomial forest controls incl repeated edge powers
for n in (2,3,4):
    edges=list(combinations(range(n),2))
    for _ in range(25):
        m=tuple(rng.randrange(4) for _ in edges)
        assert forest_value({m:Q(1)},n,edges)==1
        cnt+=1
print("exact Gaussian polynomial / forest integration controls",cnt)

# Repeated-index permanent bound tested with nonnegative abs matrices, exact.
def permanent(A):
    return sum((prodq(A[i][p[i]] for i in range(len(A))) for p in permutations(range(len(A)))),Q(0))
def prodq(xs):
    a=Q(1)
    for x in xs:a*=x
    return a
cnt=0
for n in range(1,4):
    for ds in product(range(4),repeat=n):
        if sum(ds)>7:continue
        A=[[Q(rng.randrange(6),9) for j in range(n)] for i in range(n)]
        inds=[i for i,d in enumerate(ds) for _ in range(d)]
        P=permanent([[A[i][j] for j in inds] for i in inds])
        H=max(map(sum,A)); assert P<=prodq(factorial(d) for d in ds)*H**sum(ds)
        cnt+=1
print("exact repeated-index permanent controls",cnt)

cnt=0
for d,k in product(range(25),repeat=2):
    assert factorial(d+k)<=2**(d+k)*factorial(d)*factorial(k)
    assert k+1<=4**k
    # marked additional 1,2 derivative endpoints
    for a in (1,2):
        assert factorial(d+k+a)<=16**(d+k+a)*factorial(d)*factorial(k)
    cnt+=1
for r in range(80):
    # sqrt(k!)≤4^k E|Z|^k, square. Odd moments use pi<4.
    e=Q(factorial(2*r),2**r*factorial(r))
    assert factorial(2*r)<=4**(4*r)*e*e
    o_sq=Q(2**(2*r+1)*factorial(r)**2,4)
    assert factorial(2*r+1)<=4**(4*r+2)*o_sq
print("factorial, marked endpoints, independent moment controls",cnt+160)

# body deletion finite exact signed hard-core weights with small hit, and test
# extraction ratio (one term per actual chosen subset).
cnt=0
for n in range(1,7):
    ports=list(range(n)); allmask=(1<<n)-1
    for _ in range(30):
        bodies=[]
        for i,j in product(ports,repeat=2):
            if i>j:continue
            mask=(1<<i)|(1<<j); w=Q(rng.randrange(-2,3),1000*n)
            if w:bodies.append((mask,w))
        # exact partition of disjoint body polymers by occupied bit mask
        def z(U):
            dp={0:Q(1)}
            for m,w in bodies:
                if m&~U:continue
                for k,v in list(dp.items()):
                    if not m&k:dp[k|m]=dp.get(k|m,Q(0))+v*w
            return sum(dp.values())
        Z={U:z(U) for U in range(allmask+1)}
        for U in Z:
            for i in ports:
                if U>>i&1:
                    # conservative e^δ≥1+δ: reciprocal exact rational
                    assert Z[U]!=0 and abs(Z[U^(1<<i)]/Z[U])<=Q(11,10)
                    cnt+=1
print("exact signed body deletion controls",cnt)
