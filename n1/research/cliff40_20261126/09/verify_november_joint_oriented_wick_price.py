#!/usr/bin/env python3
"""Exact rational signed Wick, oriented choices and local price controls."""
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache
from math import comb

def add(*ps):
    o={}
    for p in ps:
        for a,x in p.items():o[a]=o.get(a,F(0))+x
    return {a:x for a,x in o.items() if x}
def sc(p,x):return {a:x*y for a,y in p.items() if x*y}
def mul(p,q):
    o={}
    for a,x in p.items():
        for b,y in q.items():
            if a&b:continue
            neg=sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            c=a|b;o[c]=o.get(c,F(0))+(-1)**neg*x*y
    return {a:x for a,x in o.items() if x}
I={0:F(1)}
# Reference: mean term first, pair contraction of original sorted occupied slots.
def ref(sl,S,V):
    if not sl:return I
    i,*rest=sl
    out=mul(V[i],ref(tuple(rest),S,V))
    for k,j in enumerate(rest):
        out=add(out,sc(ref(tuple(rest[:k]+rest[k+1:]),S,V),(-1)**k*S[i][j]))
    return out
# Enumerate independently selected oriented options, check matching consistency.
def oriented(sl,SW,VW,r):
    opts={i:[('d',)] + [('m',p) for p in range(len(VW))]
        + [('p',j,w) for j in sl if j>i for w in range(len(SW))] for i in sl}
    ans={}
    for vals in product(*(opts[i] for i in sl)):
        m=dict(zip(sl,vals));targets=[v[1] for v in vals if v[0]=='p']
        if len(set(targets))!=len(targets) or set(targets)!={j for j,v in m.items() if v[0]=='d'}:continue
        def actual(seq):
            if not seq:return I
            i,*rest=seq;v=m[i]
            if v[0]=='m':return mul(VW[v[1]][i],actual(tuple(rest)))
            assert v[0]=='p'
            j,w=v[1:];k=rest.index(j)
            return sc(actual(tuple(rest[:k]+rest[k+1:])),(-1)**k*(SW[w][i][j]/r)*r)
        ans=add(ans,actual(sl))
    return ans

count=0
for n in range(1,5):
    for a,b,r in product([-1,0,2],[-2,1], [F(1,2),F(3,2)]):
        SW=[]
        for w in range(2):
            S=[[F(0)]*n for _ in range(n)]
            for i,j in combinations(range(n),2):S[i][j]=F((a if w==0 else b)*(i+j+1));S[j][i]=-S[i][j]
            SW.append(S)
        VW=[[{1<<(i%3):F(a)} for i in range(n)],[{1<<((i+1)%3):F(b)} for i in range(n)]]
        S=[[sum(w[i][j] for w in SW) for j in range(n)] for i in range(n)]
        V=[add(*(w[i] for w in VW)) for i in range(n)]
        sl=tuple(range(n));assert ref(sl,S,V)==oriented(sl,SW,VW,r)
        # Each selected pair has distinct original receiver and its exact charge.
        count+=1
print("signed shifted Wick vs oriented paid selections",count)

# Root price mark and degree reserve exact rational controls.
n=0
for A,h,B in product([F(0),F(1,2),F(1),F(3,2)], [F(2),F(3),F(5)], [F(0),F(2),F(7)]):
    assert A<h
    for p in range(0,13):
        term=(A/h)**p + (B/h)*p*(A/h)**(p-1) if p else F(1)
        assert term<=1+B/(h-A)
        if p>=6:
            a=A/h;b=B/h
            assert term<=a**6+b*a**5*(6/(1-a)+a/(1-a)**2)
        n+=1
print("degree and marked-root reserve",n)

# Payer/receiver geometric grade convolution.
n=0
for r,al,mu in product([F(1,2),F(2),F(3)], [F(0),F(1),F(5)], [F(0),F(1,3),F(3)]):
    A=r+al/r+mu
    for p in range(9):
        s=sum(comb(p,k)*comb(p-k,l)*r**k*(al/r)**l*mu**(p-k-l)
              for k in range(p+1) for l in range(p-k+1))
        assert s==A**p
        n+=1
print("exact slot type multinomial",n)

# Physical odd tag saturation, one cold face with M possible tags.
n=0
for m in range(1,5):
    # every chosen occurrence has its literal tag, not independent copies
    for tags in product(range(m),repeat=4):
        p=I
        for tag in tags:p=mul(p,{1<<tag:F(1)})
        if p: assert len(set(tags))==len(tags)<=m
        n+=1
    for k in range(m+1):
        s=F(1,32);assert s**(-k)<=s**(-m)
        n+=1
print("physical cold saturation and extraction",n)

# Two witness families share one original rare event; no duplicated cost.
n=0
for m in range(1,8):
    for o,c in product(range(1<<m),repeat=2):
        h=F(1,100)
        assert h**(2*(o|c).bit_count())<=h**(o.bit_count()+c.bit_count())
        n+=1
print("joint union alarm half-reserve",n)
