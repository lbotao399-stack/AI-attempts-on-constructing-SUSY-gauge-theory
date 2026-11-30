#!/usr/bin/env python3
"""Exact finite projection/translation algebra and shared kept-mask grouping."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache
from math import factorial
from random import Random
r=Random(14389);N=6;n=3;m=3;zero=(0,)*N
ONE={(0,zero):Q(1)}
def add(*xs):
    z={}
    for x in xs:
        for k,v in x.items():z[k]=z.get(k,Q(0))+v
    return {k:v for k,v in z.items() if v}
def sc(x,a):return {k:v*a for k,v in x.items() if v*a}
def mul(a,b):
    z={}
    for (i,g),v in a.items():
        for (j,h),w in b.items():
            if i&j:continue
            k=(i|j,tuple(s+t for s,t in zip(g,h)));z[k]=z.get(k,Q(0))+v*w
    return {k:v for k,v in z.items() if v}
def exp(x):
    ans=ONE;p=ONE
    for k in range(1,m+1):p=mul(p,x);ans=add(ans,sc(p,Q(1,factorial(k))))
    assert not mul(p,x);return ans
def z(i):return {(0,tuple(1 if j==i else 0 for j in range(N))):Q(1)}
def btag(k):return {(1<<k,zero):Q(1)}
def expect(a,C):
    @lru_cache(None)
    def mom(g):
        if not sum(g):return Q(1)
        if sum(g)%2:return Q(0)
        i=next(i for i,v in enumerate(g) if v);h=list(g);h[i]-=1
        return sum((C[i][j]*h[j]*mom(tuple(h[k]-(k==j) for k in range(N))) for j in range(N) if h[j]),Q(0))
    out={}
    for (k,g),v in a.items():out[(k,zero)]=out.get((k,zero),Q(0))+v*mom(g)
    return {k:v for k,v in out.items() if v}
def pnorm(b,C):
    a=add(*(mul(b[i],z(i)) for i in range(n)));q=sc(add(*(sc(mul(b[i],b[j]),C[i][j]) for i,j in product(range(n),repeat=2))),Q(1,2));return exp(add(a,sc(q,-1)))
def cov(B):return [[sum(Q(x*y) for x,y in zip(row,col))+int(i==j) for j,col in enumerate(B)] for i,row in enumerate(B)]
def f(xs):return add(ONE,sc(xs[0],Q(1,3)),sc(mul(xs[1],xs[2]),Q(-2,5)),mul(mul(xs[0],xs[1]),xs[1]))
def w(x):return add(ONE,sc(x,Q(1,7)),mul(x,x))
count=0
for _ in range(80):
    C=cov([[r.randrange(-2,3) for j in range(n)] for i in range(n)])
    t=r.randrange(n);ct=C[t][t];d=[[C[i][t]*C[t][j]/ct for j in range(n)] for i in range(n)]
    R=[[C[i][j]-d[i][j] for j in range(n)] for i in range(n)]
    b=[add(*(sc(btag(k),Q(r.randrange(-2,3),7)) for k in range(m))) for i in range(n)]
    full=[[Q(0) for j in range(N)] for i in range(N)]
    for i,j in product(range(n),repeat=2):full[i][j]=C[i][j]
    direct=expect(mul(pnorm(b,C),mul(w(z(t)),f([z(i) for i in range(n)]))),full)
    # projection P_c only on z_t, independent residual; translate ONLY analytic F.
    c=[{} for i in range(n)];c[t]=add(*(sc(b[i],C[t][i]/ct) for i in range(n)))
    X=[add(sc(z(t),C[i][t]/ct),z(n+i),*(sc(b[j],R[i][j]) for j in range(n))) for i in range(n)]
    separate=[[Q(0) for j in range(N)] for i in range(N)];separate[t][t]=ct
    for i,j in product(range(n),repeat=2):separate[n+i][n+j]=R[i][j]
    rhs=expect(mul(pnorm(c,C),mul(w(z(t)),f(X))),separate)
    assert direct==rhs;count+=1
# Group exact kept defects per coarse watch root; no product of per-label probabilities.
groups=0
for gates in product((0,1),repeat=4):
    vals=[Q(3,2),Q(4,5),Q(7,3),Q(2,3)];root=[0,0,1,1]
    def prodq(xs):
        y=Q(1)
        for x in xs:y*=x
        return y
    lhs=prodq(vals[i] if gates[i] else 1 for i in range(4))
    ds=[(1-gates[i])*(1/vals[i]-1) for i in range(4)]
    group={0:[],1:[]}
    for k in range(2):
        ids=[i for i in range(4) if root[i]==k];g=Q(1)
        for nsel in range(1,len(ids)+1):
            for S in combinations(ids,nsel):g+=prodq(ds[i] for i in S)
        group[k]=g
    assert lhs==prodq(vals)*prodq(group.values());groups+=1
print(f'PASS {count} exact partial Gaussian projection/analytic-factor-only shift, {groups} exact kept-mask grouped product identities.')
# If the real kept/rough factor is shifted as well as paying the projected density,
# it double counts its response even for a polynomial test.
C=[[Q(int(i==j)) for j in range(n)] for i in range(n)];b=[btag(0),{},{}]
F=[[Q(int(i==j and i<n)) for j in range(N)] for i in range(N)]
assert expect(mul(pnorm(b,C),z(0)),F)==btag(0)
assert expect(mul(pnorm(b,C),add(z(0),btag(0))),F)==sc(btag(0),2)
assert not expect(z(0),F)
print('PASS explicit negative controls: dropping projected density or double-shifting its held real test.')
