#!/usr/bin/env python3
"""Exact finite controls, not a Monte Carlo/PDE proof of physical measure."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from collections import defaultdict
rng=Random(143208)

def clover(x,L):
    def path(steps):
        y=list(x); E=[]
        for d,sgn in steps:
            if sgn<0:
                y[d]=(y[d]-1)%L; E.append((tuple(y),d,sgn))
            else:
                E.append((tuple(y),d,sgn)); y[d]=(y[d]+1)%L
        assert tuple(y)==x
        return E
    out=[]
    for i,j in combinations(range(4),2):
        out+=[path([(i,1),(j,1),(i,-1),(j,-1)]),path([(j,1),(i,-1),(j,-1),(i,1)]),
              path([(i,-1),(j,-1),(i,1),(j,1)]),path([(j,-1),(i,1),(j,1),(i,-1)])]
    return out
geom=0
for L in range(2,7):
    for x in product(range(L),repeat=4):
        W=clover(x,L); E={(base,d) for w in W for base,d,sgn in w}
        assert len(W)==24 and sum(map(len,W))==96 and len(E)<=56
        if L>=3: assert len(E)==56
        for w in W:
            inv=[(base,d,-sgn) for base,d,sgn in reversed(w)]
            assert {(b,d) for b,d,_ in inv}=={(b,d) for b,d,_ in w}
        geom+=1

# exact commutative even squarefree independent labelled letters
# each letter ζ_r p_x is even and a repeated ζ_r annihilates it.
def mul(A,B):
    C=defaultdict(F)
    for a,x in A.items():
        for b,y in B.items():
            if not a&b:C[a|b]+=x*y
    return {a:x for a,x in C.items() if x}
def scalar(A,c):return {k:c*v for k,v in A.items() if c*v}
one={0:F(1)}
for _ in range(1200):
    n=rng.randrange(0,8); ticket=F(rng.randrange(-3,4))
    guards=[F(1) if ticket else F(rng.randrange(5),4) for r in range(n)]
    a=[F(rng.randrange(-3,4),rng.randrange(1,5)) for r in range(n)]
    P=one; Q=one
    for r in range(n):
        letter={1<<r:a[r]}; assert mul(letter,letter)=={}
        P=mul(P,{0:F(1),1<<r:a[r]}); Q=mul(Q,{0:F(1),1<<r:a[r]*guards[r]})
    assert scalar(P,ticket)==scalar(Q,ticket)

# Exact union/cardinality + multiplicative positive coordinate fee, no independent warning.
for _ in range(2000):
    n,N=rng.randrange(12),rng.randrange(15)
    T0={rng.randrange(60) for i in range(rng.randrange(20))}
    reads=[{rng.randrange(60) for i in range(rng.randrange(N+1))} for r in range(n)]
    T=set(T0).union(*reads)
    q=F(rng.randrange(2,9),2); A=F(rng.randrange(6),3); alarm=F(rng.randrange(6),6)
    vals=[F(rng.randrange(7),3) for i in range(n)]
    l=A*alarm*q**len(T); r=A*alarm*q**len(T0)
    for v in vals:l*=v;r*=v*q**N
    assert len(T)<=len(T0)+N*n and l<=r

# Exact rational quaternion jets of 4-link oriented products at arbitrary
# compact real base. exp(ta) to second order uses 1+t a+t² a²/2.
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(a,b):return tuple(x*b for x in a)
def qm(a,b):
    w,x,y,z=a; v,s,t,u=b
    return w*v-x*s-y*t-z*u,w*s+x*v+y*u-z*t,w*t-x*u+y*v+z*s,w*u+x*t-y*s+z*v
def norm2(a):return sum(x*x for x in a)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
I=(F(1),F(0),F(0),F(0)); Z=(F(0),)*4
rot=[I,(F(3,5),F(4,5),F(0),F(0)),(F(5,13),F(0),F(12,13),F(0)),(F(0),F(0),F(0),F(1))]
for _ in range(1600):
    P=[I,Z,Z]
    for j in range(4):
        U=rng.choice(rot); A=(F(0),)+tuple(F(rng.randrange(-3,4),6) for k in range(3))
        assert norm2(U)==1 and norm2(A)<=1
        if rng.randrange(2):
            X=[U,qm(A,U),sc(qm(qm(A,A),U),F(1,2))]
        else:
            U=conj(U); X=[U,sc(qm(U,A),-1),sc(qm(qm(U,A),A),F(1,2))]
        P=[qm(P[0],X[0]),add(qm(P[0],X[1]),qm(P[1],X[0])),add(add(qm(P[0],X[2]),qm(P[1],X[1])),qm(P[2],X[0]))]
    assert norm2(P[0])==1 and norm2(P[1])<=16 and norm2(sc(P[2],2))<=256
print(f'PASS actual clover paths {geom}, squarezero/whole ticket 1200, union/shared alarm fee 2000, unitary 4-link jet 1600')
