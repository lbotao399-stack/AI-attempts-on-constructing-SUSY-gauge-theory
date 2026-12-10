#!/usr/bin/env python3
"""Independent raw Grassmann coherent-kernel test versus CAR generators."""
from itertools import product
from fractions import Fraction as Q
from math import factorial
n=6; V=1<<n
def inv(a,b):
    return sum((b&((1<<j)-1)).bit_count() for j in range(2*n) if (a>>j)&1)
def add(*ps):
    z={}
    for p in ps:
        for k,v in p.items(): z[k]=z.get(k,0)+v
    return {k:v for k,v in z.items() if v}
def scale(p,r): return {k:r*v for k,v in p.items() if r*v}
def mul(p,q):
    out={}
    for a,u in p.items():
        for b,v in q.items():
            if a&b: continue
            c=a|b
            out[c]=out.get(c,0)+(-1)**inv(a,b)*u*v
    return {k:v for k,v in out.items() if v}
def bilinear(A):
    return {(1<<i)|(1<<(n+j)):A[i][j] for i,j in product(range(n),repeat=2) if A[i][j]}
I=[[int(i==j) for j in range(n)] for i in range(n)]
S=bilinear(I); expS={0:1}; sp={0:1}
for k in range(1,n+1):
    sp=mul(sp,S); expS=add(expS,scale(sp,Q(1,factorial(k))))
def op(p):
    # coefficient barξ_I ξ'_J of degree k+k, ordered ↑ bar then ↑ ξ',
    # compared to identity coherent/kernel convention; no determinant computation.
    a={}
    for mask,v in p.items():
        i=mask&(V-1);j=mask>>n;k=i.bit_count()
        assert k==j.bit_count()
        a[(i,j)]=v*(-1)**(k*(k-1)//2)
    return a
assert op(expS)=={(s,s):1 for s in range(V)}
# CAR direct occupation bit action; independent implementation of dGamma.
def dg(A):
    r={}
    for s,i,j in product(range(V),range(n),range(n)):
        if not (s>>j)&1 or not A[i][j]: continue
        t=s^(1<<j)
        if (t>>i)&1: continue
        out=t|(1<<i)
        sign=(-1)**((s&((1<<j)-1)).bit_count()+(t&((1<<i)-1)).bit_count())
        r[(out,s)]=r.get((out,s),0)+A[i][j]*sign
    return {k:v for k,v in r.items() if v}
def mm(A,B):
    z={}
    for (i,j),a in A.items():
        for (j2,k),b in B.items():
            if j==j2: z[(i,k)]=z.get((i,k),0)+a*b
    return {k:v for k,v in z.items() if v}
def small(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
L3=[[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]]
Ls=[[[A[i%3][j%3] if i//3==j//3 else 0 for j in range(n)] for i in range(n)] for A in L3]
N=dg(I); cap=op(mul(expS,scale(S,-1)))
assert cap==scale(N,-1)
raw={}; cas={}; first=second=omit=0
for A in Ls:
    J=scale(bilinear(A),-1)
    raw1=op(mul(expS,J)); raw2=op(mul(expS,mul(J,J)))
    F=dg(A); F2=mm(F,F); same=dg(small(A,A))
    assert raw1==scale(F,-1)
    assert raw2==add(F2,scale(same,-1))
    first+=V*V; second+=V*V
    omit+=sum(raw2.get(k,0)!=F2.get(k,0) for k in set(raw2)|set(F2))
    raw=add(raw,raw2);cas=add(cas,scale(F2,-1))
assert raw==add(scale(N,2),scale(cas,-1))
assert add(scale(cap,2),raw,cas)=={}
assert mm(N,cas)==mm(cas,N)
assert all(cas.get((i,j),0)==cas.get((j,i),0) for i,j in product(range(V),repeat=2))
def apply(A,v):
    out={}
    for (i,j),a in A.items():
        if j in v:out[i]=out.get(i,0)+a*v[j]
    return {k:a for k,a in out.items() if a}
# Occupy one mode from each spin block with a traceless symmetric color vector.
v={(1<<0)|(1<<3):1,(1<<1)|(1<<4):-1}
assert apply(cas,v)==scale(v,6)
assert apply(raw,v)==scale(v,-2)
# Independent multi-source disjoint spin triplet product. Exact coefficient of
# simultaneous literal Grassmann fourth-order jet must equal operator product.
A=[[L3[0][i][j] if i<3 and j<3 else 0 for j in range(n)] for i in range(n)]
B=[[L3[1][i-3][j-3] if i>=3 and j>=3 else 0 for j in range(n)] for i in range(n)]
Ja=scale(bilinear(A),-1);Jb=scale(bilinear(B),-1)
qa=op(mul(expS,mul(Ja,Ja)));qb=op(mul(expS,mul(Jb,Jb)))
combined=op(mul(expS,mul(mul(Ja,Ja),mul(Jb,Jb))))
assert combined==mm(qa,qb)==mm(qb,qa)
assert combined
# One-block overlapping raw fourth-order jets must NOT be the product.
overlap=op(mul(expS,mul(mul(Ja,Ja),mul(Ja,Ja))))
assert overlap!=mm(qa,qa)
print(f'PASS: {first} raw first and {second} second Grassmann/CAR matrix entries, {omit} omitted-slot witnesses, 4096 disjoint fourth-order jet/product entries, 1 overlapping-product veto, negative spin-2 quartic check')
