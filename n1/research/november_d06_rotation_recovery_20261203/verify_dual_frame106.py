#!/usr/bin/env python3
"""Independent exact checker for the complete dual frame and its active drift."""
from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(1066)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def mul(A,B):return [[dot(r,c) for c in zip(*B)] for r in A]
def mv(A,b):return tuple(dot(r,b) for r in A)
def tr(A):return list(map(list,zip(*A)))
def ident():return [[F(i==j) for j in range(3)] for i in range(3)]
def inv(A):
    M=[r[:] + z for r,z in zip(A,ident())]
    for i in range(3):
        p=next(j for j in range(i,3) if M[j][i])
        M[i],M[p]=M[p],M[i];v=M[i][i];M[i]=[x/v for x in M[i]]
        for j in range(3):
            if j!=i:
                v=M[j][i];M[j]=[x-v*y for x,y in zip(M[j],M[i])]
    return [r[3:] for r in M]
def init():return [[F(0)]*3 for _ in range(3)]
def rot():
    d=tuple(F(rng.randrange(-3,4)) for _ in range(3));n=dot(d,d);w=(1-n)/(1+n);x,y,z=(2*v/(1+n) for v in d)
    return [[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],[2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],[2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]
n=0;pairs=0;vardrift=0
for _ in range(60):
    X=[tuple(F(rng.randrange(-5,6)) for k in range(3)) for i in range(6)]
    U=[tuple(F(rng.randrange(-5,6)) for k in range(3)) for i in range(5)]
    try:S=inv(mul(tr(X),X)); T=inv(mul(tr(U),U))
    except StopIteration:continue
    V=[mv(S,v) for v in X];Q=[mv(T,u) for u in U];R=rot()
    assert mul(tr(V),X)==ident() and mul(tr(Q),U)==ident()
    M=init();D=[F(0)]*3;Dr=[F(0)]*3;HZ=[F(0)]*3
    for i,j in product(range(len(X)),range(len(U))):
        v,Vv=X[i],V[i];a,b=mv(R,U[j]),mv(R,Q[j])
        w,z=cross(a,v),cross(b,Vv);h=dot(v,a)
        dwz=cross(cross(w,b),Vv);dzw=cross(cross(z,a),v)
        for k in range(3):
            D[k]+=dwz[k];Dr[k]+=dzw[k];HZ[k]+=h*z[k]
            for l in range(3):M[k][l]+=w[k]*z[l]
        vardrift+=any(dwz);pairs+=1
    assert M==[[2*x for x in r] for r in ident()]
    assert all(v==0 for v in D+Dr+HZ)
    n+=1
print(f"PASS {n} complete dual frames, {pairs} individual ordered tangent pairs, {vardrift} nonzero individual drifts (sum zero)")
