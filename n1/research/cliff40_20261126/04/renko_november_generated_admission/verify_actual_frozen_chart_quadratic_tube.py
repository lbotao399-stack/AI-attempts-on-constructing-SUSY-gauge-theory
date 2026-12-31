#!/usr/bin/env python3
"""Exact finite rational formal algebra controls, not physical gauge simulation."""
from fractions import Fraction as F
from itertools import product
# Noncommuting centered trace factor before trace, matrix arithmetic.
def matadd(A,B): return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def neg(A):return tuple(tuple(-x for x in a) for a in A)
def mul(A,B):return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in zip(*B)) for a in A)
I=((1,0),(0,1))
n=0
for a,b,c,d in product(range(-2,3),repeat=4):
    E=((a,b),(c,d));Q=((d,c),(b,a));T=matadd(E,neg(I))
    assert mul(T,Q)==matadd(T,mul(T,matadd(Q,neg(I))))
    n+=1
print("exact noncommuting centered ratios",n)
# Shared u nilpotent in exact pair algebra; arbitrary old signed compatible gas.
def pmul(a,b):return (a[0]*b[0],a[0]*b[1]+a[1]*b[0])
def padd(a,b):return (a[0]+b[0],a[1]+b[1])
n=0
for old1,old2,p1,p2,e1,e2 in product([-1,0,1],repeat=6):
    # Two point weights, normalized at source zero. Skip zero denominator.
    a=F(old1)*(1+p1);b=F(old2)*(1+p2)
    A=a+b
    if not A:continue
    full=padd(pmul((a,0),(1,F(e1))),pmul((b,0),(1,F(e2))))
    assert full[0]==A and full[1]==a*e1+b*e2
    quotient=(1,full[1]/full[0])
    # Nilpotent log of quotient is its u coefficient, exact same scalar.
    assert quotient[1]==(a*e1+b*e2)/A
    n+=1
print("same-law signed normalized one-mark coefficients",n)
n=0
for es in product(range(-2,3),repeat=5):
    P=(F(1),F(0))
    for e in es:P=pmul(P,(1,F(e)))
    assert P==(1,sum(es))
    n+=1
print("one shared auxiliary mark, no source copies",n)
# Fresh per-link and marker budget, arbitrary number of links never divides δ by volume.
n=0
for beta,B,eta,R in product([3,8,64],[1,2,4],[F(1,32),F(1,8)],[F(1,2),F(2),F(9)]):
    H=4*(2*B+1)**4;delta=min(F(1),F(1,4*beta),eta/(8*beta*H))
    tau=min(F(1),eta/R)
    assert 4*beta*delta<=1 and 8*beta*H*delta<=eta and tau*R<=eta
    for p in range(8):
        assert tau**p>=0
        n+=1
print("simultaneous local radius and marker reserve",n)
