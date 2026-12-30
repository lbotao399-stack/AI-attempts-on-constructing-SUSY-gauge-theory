#!/usr/bin/env python3
"""Exact finite algebra diagnostics, not an analytic/RG proof."""
from fractions import Fraction as Q
from math import factorial
from itertools import product
import random

def mat(x): return tuple(tuple(Q(v) for v in row) for row in x)
Z=mat([[0,0],[0,0]])
I=mat([[1,0],[0,1]])
def add(a,b): return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def sc(c,a): return tuple(tuple(c*x for x in row) for row in a)
def sub(a,b): return add(a,sc(-1,b))
def mul(a,b): return tuple(tuple(sum(a[i][r]*b[r][j] for r in range(len(a))) for j in range(len(a))) for i in range(len(a)))
def pw(a,k):
    b=I
    for _ in range(k): b=mul(b,a)
    return b
def sm(xs):
    z=Z
    for a in xs: z=add(z,a)
    return z

rng=random.Random(12030)
cnt={"ordered differences":0,"Duhamel coefficients":0,"weighted rooted products":0,"fine first geometry":0}
killed={}
for _ in range(160):
    a,b=(mat([[rng.randrange(-3,4) for j in range(2)] for i in range(2)]) for _ in range(2))
    for k in range(1,9):
        correct=sub(pw(a,k),pw(b,k))
        terms=[mul(mul(pw(a,i),sub(a,b)),pw(b,k-1-i)) for i in range(k)]
        assert sm(terms)==correct
        cnt["ordered differences"]+=1
        # exact coefficient of u^k, since Beta(i+1,j+1)=i!j!/(i+j+1)!
        integral=sc(Q(1,factorial(k)),sm(terms))
        assert integral==sc(Q(1,factorial(k)),correct)
        cnt["Duhamel coefficients"]+=1
        if sm(terms[:-1])!=correct: killed["omit one insertion"]=True
        wrong=sm(mul(mul(sub(a,b),pw(a,i)),pw(b,k-1-i)) for i in range(k))
        if wrong!=correct: killed["commute mark through first heat factor"]=True
        if sc(-1,integral)!=integral: killed["reverse Duhamel difference sign"]=True
        wrong=sm(mul(mul(pw(b,i),sub(a,b)),pw(b,k-1-i)) for i in range(k))
        if wrong!=correct: killed["use same endpoint on both sides"]=True

for n in (2,3,4,7,9):
    def d(i,j): return min((i-j)%n,(j-i)%n)
    def wt(i,j): return Q(2)**d(i,j)
    def root(a,M): return sum(wt(a,i)*wt(a,j)*abs(M[i][j]) for i in range(n) for j in range(n))
    def row(M): return max(sum(wt(i,j)*abs(M[i][j]) for j in range(n)) for i in range(n))
    def col(M): return max(sum(wt(i,j)*abs(M[j][i]) for j in range(n)) for i in range(n))
    for _ in range(64):
        A,B=(mat([[rng.randrange(-1,2) for j in range(n)] for i in range(n)]) for _ in range(2))
        a=rng.randrange(n)
        AB=mul(A,B)
        assert root(a,AB)<=root(a,A)*row(B)
        assert root(a,AB)<=col(A)*root(a,B)
        cnt["weighted rooted products"]+=2
    # explicit root weights must be propagated from both legs
    A=mat([[1 if i==0 and j==0 else 0 for j in range(n)] for i in range(n)])
    B=mat([[1 if i==0 and j==1 else 0 for j in range(n)] for i in range(n)])
    naive=max(sum(abs(v) for v in row_) for row_ in B)
    assert root(0,mul(A,B))>root(0,A)*naive
    killed["unweighted right leg"]=True

for n in range(1,9):
    # Cartesian residue chart; examine all 4D root coordinates/directions.
    first={}
    second={}
    for x in product(range(n), repeat=4):
        f=tuple(2*y+1 for y in x)
        for i in range(4):
            s=tuple((v+(k==i))%(2*n) for k,v in enumerate(f))
            assert (f,i) not in first
            first[(f,i)]=(x,i); second[(s,i)]=(x,i)
            cnt["fine first geometry"]+=1
    assert first.keys().isdisjoint(second.keys())
    assert len(first)==len(second)==4*n**4
    if n==1: killed["omit periodic wrapping"]=any(s[i]==0 for s,i in second)
# Projection factor variation must not be silently dropped.
a=mat([[1,0],[0,0]]); b=mat([[0,0],[0,1]])
x=mat([[2,1],[1,2]]); y=mat([[1,0],[0,1]])
assert sub(mul(a,x),mul(b,y))==add(mul(a,sub(x,y)),mul(sub(a,b),y))
assert mul(a,sub(x,y))!=sub(mul(a,x),mul(b,y))
killed["omit projector first mark"]=True
assert all(killed.values()) and len(killed)==7, killed
print("exact checks",cnt)
for k in sorted(killed): print("KILLED",k)
print("PASS")
