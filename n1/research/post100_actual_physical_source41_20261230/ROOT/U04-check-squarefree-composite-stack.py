#!/usr/bin/env python3
"""Exact rational finite checks for ed3decc6/fc603b77 squarefree composite
stack, not a replacement for the mathematical proof or actual gauge estimate."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import random
rng=random.Random(1787)
def plus(a,b):
    c=dict(a)
    for i,x in b.items():
        c[i]=c.get(i,Q(0))+x
        if not c[i]: del c[i]
    return c
def sc(a,x): return {i:v*x for i,v in a.items() if v*x}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            k=i|j;c[k]=c.get(k,Q(0))+x*y
    return {k:v for k,v in c.items() if v}
def const(x): return {0:Q(x)} if x else {}
def matmul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A): return list(map(list,zip(*A)))
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scalar(A,c): return [[x*c for x in row] for row in A]
def I(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def inv(A):
    n=len(A); M=[row+eye for row,eye in zip([list(row) for row in A],I(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]);M[i],M[j]=M[j],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for j in range(n):
            if j!=i:
                q=M[j][i];M[j]=[x-q*y for x,y in zip(M[j],M[i])]
    return [row[n:] for row in M]
def pf(A):
    @lru_cache(None)
    def rec(xs):
        if not xs:return {0:Q(1)}
        s={};i=xs[0]
        for j in range(1,len(xs)):
            x=xs[j];rest=xs[1:j]+xs[j+1:]
            s=plus(s,sc(mul(A[i][x],rec(rest)),(-1)**(j-1)))
        return s
    return rec(tuple(range(len(A))))
def asp(A): return [[const(x) for x in r] for r in A]
def skew(n):
    A=[[Q(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            A[i][j]=Q(rng.randint(-3,3),rng.randint(1,3)); A[j][i]=-A[i][j]
    return A
def sourcepoly(A,Bs):
    P=asp(A)
    for k,B in enumerate(Bs):
        P=[[plus(P[i][j],{1<<k:B[i][j]} if B[i][j] else {}) for j in range(len(A))] for i in range(len(A))]
    return P
def prodscalar(ls):
    p={0:Q(1)}
    for j,l in enumerate(ls):p=mul(p,{0:Q(1),1<<j:l})
    return p
def trace(A):return sum(A[i][i] for i in range(len(A)))
checks=0
for N,V,L in [(4,2,1),(4,2,2),(6,3,1),(6,2,2)]:
    for rep in range(8):
        A=skew(N)
        while pf(asp(A)).get(0,Q(0))==0:A=skew(N)
        p0=pf(asp(A))[0];K=inv(A)
        # True cells have disjoint site blocks; low rank2 labels overlap all.
        Rs=[];Js=[];ds=[]
        for i in range(V):
            Rs.append(I(N)[2*i:2*i+2]);Js.append(skew(2));ds.append(Q(rng.randint(-2,2),3))
        for i in range(L):
            Rs.append([[Q(rng.randint(-2,2)) for _ in range(N)] for _ in range(2)])
            Js.append(skew(2));ds.append(Q(0))
        Bs=[matmul(matmul(tr(R),J),R) for R,J in zip(Rs,Js)]
        direct=sc(pf(sourcepoly(A,Bs)),1/p0)
        direct=mul(direct,prodscalar([-d for d in ds]))
        R=sum(Rs,[]);S=matmul(matmul(R,K),tr(R));n=len(R)
        # delete only same LABEL blocks, no projection in physical slot space
        for i in range(n):
            for j in range(n):
                if i//2==j//2:S[i][j]=0
        Z=[[{} for _ in range(n)]for _ in range(n)]
        for k,J in enumerate(Js):
            for i,j in product(range(2),repeat=2):
                if J[i][j]:Z[2*k+i][2*k+j]={1<<k:J[i][j]}
        B=[asp(S)[i]+asp(I(n))[i] for i in range(n)]+[asp(scalar(I(n),-1))[i]+Z[i] for i in range(n)]
        h=pf(B);h=sc(h,1/h[0])
        ls=[trace(matmul(K,B))/2-d for B,d in zip(Bs,ds)]
        reconstructed=mul(h,prodscalar(ls))
        for mask in range(1<<(V+L)):
            assert direct.get(mask,Q(0))==reconstructed.get(mask,Q(0))
            checks+=1
        # Original is separately affine in the true rank2 low labels;
        # evaluate all low w=1 and compare squarefree all-cell coefficient.
        A1=A
        for E in Bs[V:]:A1=add(A1,E)
        true=sc(pf(sourcepoly(A1,Bs[:V])),1/p0)
        true=mul(true,prodscalar([-d for d in ds[:V]]))
        base=(1<<V)-1
        assert true.get(base,Q(0))==sum(reconstructed.get(base|(m<<V),Q(0)) for m in range(1<<L))
        checks+=1
print(f'PASS {checks} exact rational squarefree and low-label evaluation checks')
