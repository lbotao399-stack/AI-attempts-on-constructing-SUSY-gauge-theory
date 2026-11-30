#!/usr/bin/env python3
"""Exact rational finite nilpotent tests of masked coverage restoration.
Fugacity t is truncated at degree 3, independent of 3 squarefree marks.
The ordinary activities may have a source-zero scalar coefficient in positive t degree.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial
import random

D = 3

def add(*xs):
    r = {}
    for x in xs:
        for k,v in x.items(): r[k] = r.get(k,Q(0))+v
    return {k:v for k,v in r.items() if v}
def scale(x,a): return {k:v*a for k,v in x.items() if v*a}
def mul(x,y):
    z={}
    for (i,m),a in x.items():
        for (j,n),b in y.items():
            if i+j<=D and not m&n:
                k=(i+j,m|n);z[k]=z.get(k,Q(0))+a*b
    return {k:v for k,v in z.items() if v}
ONE={(0,0):Q(1)}
def prod(xs):
    z=ONE
    for x in xs:z=mul(z,x)
    return z
def exp(x):
    assert (0,0) not in x
    z=ONE; p=ONE
    for n in range(1,D+4):p=mul(p,x);z=add(z,scale(p,Q(1,factorial(n))))
    assert not mul(p,x)
    return z
def log(x):
    a=add(x,scale(ONE,-1)); assert (0,0) not in a
    z={};p=ONE
    for n in range(1,D+4):p=mul(p,a);z=add(z,scale(p,Q((-1)**(n-1),n)))
    assert not mul(p,a)
    return z
def inv(x):
    a=x[(0,0)];y=scale(x,1/a);return scale(exp(scale(log(y),-1)),1/a)
def subsets(xs):
    xs=tuple(xs)
    for i in range(len(xs)+1):
        yield from map(frozenset,combinations(xs,i))
def union(xs):return frozenset().union(*xs)
def comp(ids,ss):return all(not ss[i]&ss[j] for i,j in combinations(ids,2))
def gas(ids,w,ss):return add(*(prod(w[i] for i in z) for z in subsets(ids) if comp(z,ss)))
def body(x): return {(i,0):v for (i,m),v in x.items() if not m}

def randpoly(r, scalar=False):
    x={(1,0):Q(r.randint(-2,2),3),(1,1):Q(r.randint(-2,2),3),
       (0,2):Q(r.randint(-2,2),3),(0,4):Q(r.randint(-2,2),3)}
    if scalar:x[(0,0)]=Q(r.randint(-2,3))
    return {k:v for k,v in x.items() if v}

r=random.Random(143); rows=identities=quotients=zero=0
for trial in range(120):
    X=[frozenset(r.sample(range(4),r.randint(1,2))) for _ in range(3)]
    w=[randpoly(r) for _ in X]; ids=frozenset(range(len(X)))
    # Exact log grouped by DISTINCT physical occurrence support; repeated labels
    # already present in rational formal log coefficients.
    raw={T:add(*(scale(log(gas(M,w,X)),(-1)**(len(T)-len(M))) for M in subsets(T))) for T in subsets(ids) if T}
    Z={T:union(X[i] for i in T) for T in raw}
    v={T:randpoly(r) for T in raw}
    Y=[frozenset({0}),frozenset({1}),frozenset({0,1}),frozenset({2,3})]
    I=[frozenset({0}),frozenset({1}),frozenset({0,1}),frozenset({2})]
    d=[randpoly(r,True) for _ in Y]
    for F in subsets(range(4)):
        covs=[A for A in subsets(range(len(Y))) if comp(A,Y) and union(I[k] for k in A)==F]
        good={T for T in raw if not Z[T]&F}
        L=add(*(raw[T] for T in good));bad=add(*(v[T] for T in raw if T not in good))
        addi=add(*(add(scale(raw[T],-1),v[T]) for T in good))
        pref=add(add(*v.values()),scale(addi,-1));assert pref==add(L,bad)
        full=[];rest=[]
        for A in covs:
            y=union(Y[k] for k in A);da=prod(d[k] for k in A)
            opc=[i for i in ids if not X[i]&(F|y)]
            attached=add(*(scale(raw[T] if T in good else v[T],-1) for T in raw if Z[T]&y))
            omit=add(*(raw[T] for T in good if Z[T]&y))
            assert attached==add(scale(omit,-1),scale(bad,-1))
            fullrow=mul(da,gas(opc,w,X));restrow=mul(da,exp(attached))
            assert fullrow==mul(exp(pref),restrow)
            rows+=1;zero+=not da;full.append(fullrow);rest.append(restrow)
        full=add(*full);rest=add(*rest)
        assert full==mul(exp(pref),rest);identities+=1
        bg=body(full);br=body(rest)
        if bg.get((0,0),0)>0:
            assert mul(full,inv(bg))==mul(exp(add(pref,scale(body(pref),-1))),mul(rest,inv(br)))
            quotients+=1
print(f'PASS exact rational coverage row={rows}, total identities={identities}, normalized quotient={quotients}, zero forced product rows={zero}')
# Explicit signed cancellation with a zero forced label, yet positive actual
# total denominator. A nonzero optional coefficient is cut by EVERY cover.
w={(1,0):Q(2,3),(0,1):Q(-2,5)}
raw=log(add(ONE,w)); v={(0,2):Q(3,7)} # allowed formal extraction
# Each forced alternative has inventory {0}, support {0,1}, optional support {1}.
# Distinct alternatives conflict. Only singleton covers are admissible.
forced=[{(0,0):Q(2),(0,4):Q(1,3)}, {(0,0):Q(-1)}, {}]
full=add(*forced)
rest=add(*(mul(a,exp(scale(raw,-1))) for a in forced))
assert full==mul(exp(raw),rest)
assert body(full)==ONE and not forced[-1]
assert mul(full,inv(body(full)))==mul(exp(add(raw,scale(body(raw),-1))),mul(rest,inv(body(rest))))
# Bad optional cluster meets actual D, so only the extracted v charge is attached.
restbad=add(*(mul(a,exp(scale(v,-1))) for a in forced))
assert full==mul(exp(v),restbad)
assert mul(full,inv(body(full)))==mul(exp(v),mul(restbad,inv(body(restbad))))
print('PASS explicit signed +2/−1/0 forced-cover rows, exact positive unit denominator, both good-cut and bad-extraction compensation and normalized pair')
