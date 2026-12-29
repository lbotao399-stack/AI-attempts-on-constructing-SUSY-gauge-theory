#!/usr/bin/env python3
from itertools import product
from collections import defaultdict
from fractions import Fraction as F

def add(*ps):
    out=defaultdict(F)
    for p in ps:
        for k,c in p.items():out[k]+=c
    return {k:c for k,c in out.items() if c}
def mon(seq,c=1):
    if len(set(seq))!=len(seq):return {}
    sign=(-1)**sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])
    return {tuple(sorted(seq)):sign*F(c)}
def mul(p,q):
    return add(*(mon(a+b,c*d) for a,c in p.items() for b,d in q.items()))
def deriv(p,i):
    ret=[]
    for a,c in p.items():
        for j,t in enumerate(a):
            z=list(t);z[i]+=1
            ret.append(mon(a[:j]+(tuple(z),)+a[j+1:],c))
    return add(*ret)
def rank(cols):
    keys=sorted(set().union(*(set(p) for p in cols)))
    rows=[[p.get(k,F(0)) for p in cols] for k in keys]
    n=0
    for j in range(len(cols)):
        pivot=next((i for i in range(n,len(rows)) if rows[i][j]),None)
        if pivot is None:continue
        rows[n],rows[pivot]=rows[pivot],rows[n]
        d=rows[n][j];rows[n]=[a/d for a in rows[n]]
        for i in range(n+1,len(rows)):
            d=rows[i][j];rows[i]=[a-d*b for a,b in zip(rows[i],rows[n])]
        n+=1
    return n
x=(1,0);y=(0,1)
S=mon((x,y))
V=[mul(S,deriv(deriv(S,j),k)) for j,k in [(0,0),(0,1),(1,1)]]
assert V==[mon((x,y,(2,0),(1,1)),2),mon((x,y,(2,0),(0,2))),mon((x,y,(1,1),(0,2)),2)]
assert rank(V)==3
cols=[deriv(v,i) for v,i in product(V,range(2))]
assert rank(cols)==6
print('PASS three common-axis source polynomials and six independent translation images; rank 3,6')
for i,c in enumerate(cols):
    print(i,len(c),sorted(c.items()))
