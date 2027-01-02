#!/usr/bin/env python3
"""Exact square-free fugacity/moment/cumulant replay; no numerical physical-fiber claim."""
from fractions import Fraction as Q
from math import factorial
from itertools import product
from random import Random

def subsets(mask):
    s=mask
    while True:
        yield s
        if s==0:return
        s=(s-1)&mask

def partitions(mask):
    if mask==0:
        yield ();return
    b=mask & -mask
    for s in subsets(mask^b):
        B=s|b
        for rest in partitions(mask^B):yield (B,)+rest

def moments(weights,values):
    k=len(values[0]); out={}
    for mask in range(1<<k):
        out[mask]=sum(w*prod(v[j] for j in range(k) if mask>>j&1) for w,v in zip(weights,values))
    return out

def prod(a):
    p=Q(1)
    for x in a:p*=x
    return p

def mul(A,B):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            if a&b:continue
            C[a|b]=C.get(a|b,Q(0))+x*y
    return C

def formal_log(M,k):
    X=dict(M);assert X.pop(0)==1
    out={};cur={0:Q(1)}
    for n in range(1,k+1):
        cur=mul(cur,X)
        for a,x in cur.items():out[a]=out.get(a,Q(0))+Q((-1)**(n-1),n)*x
    return out

def check(M,k):
    L=formal_log(M,k)
    for a in range(1,1<<k):
        kap=sum((-1)**(len(P)-1)*factorial(len(P)-1)*prod(M[b] for b in P) for P in partitions(a))
        assert L.get(a,Q(0))==kap,(k,a)
        assert M[a]==sum(prod(L[b] for b in P) for P in partitions(a)),(k,a,'moment')
    return L

def law(rng,k,m):
    w=[rng.randrange(1,7) for _ in range(m)];s=sum(w)
    return [Q(x,s) for x in w], [[Q(rng.randrange(-3,4),3) for _ in range(k)] for _ in w]

if __name__=='__main__':
    rng=Random(20270102); count=0; mixed=0
    for k in range(1,7):
        for _ in range(8):
            w,v=law(rng,k,4); M=moments(w,v);check(M,k);count+=(1<<k)-1
            if k>1:
                a=k//2;b=k-a; w1,v1=law(rng,a,3);w2,v2=law(rng,b,3)
                ww=[x*y for x,y in product(w1,w2)];vv=[x+y for x,y in product(v1,v2)]
                L=check(moments(ww,vv),k);am=(1<<a)-1
                for m in range(1,1<<k):
                    if m&am and m&~am: assert L[m]==0;mixed+=1
                # Empty-free-support scalar mark: connected mixed coefficient vanishes.
                vv=[x+[Q(2,3)] for x in v]
                L=check(moments(w,vv),k+1)
                for m in range(1,1<<(k+1)):
                    if m&(1<<k) and m&((1<<k)-1):assert L[m]==0;mixed+=1
    print(f'PASS {count} exact fugacity/partition coefficients; {mixed} independent or scalar mixed cumulants vanish')
