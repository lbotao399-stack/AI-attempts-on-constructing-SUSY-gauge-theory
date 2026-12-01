#!/usr/bin/env python3
"""Exact finite algebra checks for the native one-slice terminal estimator."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s
r=Random(1842)
checks=0

# Noncommuting canonical / kinetic slots; avoid a numerical polar matrix
# by testing its trace consequence directly using B and B^*.
for dim in (2,3):
    KA=s.diag(*[F(1,i+1) for i in range(dim)])
    for _ in range(7):
        L=s.Matrix(dim,dim,[r.randrange(-2,3) for _ in range(dim*dim)])
        AA=L.T*L+s.eye(dim)
        B=AA*KA
        X=B.T*B
        Y=B*B.T
        E=s.Matrix(dim,dim,[r.randrange(-2,3) for _ in range(dim*dim)])
        J=s.Matrix(dim,dim,[r.randrange(-2,3) for _ in range(dim*dim)])
        E1,J1=B.T*E*B,B.T*J*B
        for n in range(2,6):
            assert s.trace(X**n)==s.trace(Y**n)
            checks+=1
            for a in range(1,n):
                assert s.trace(X**(n-a-1)*E1*X**(a-1)*J1)==s.trace(Y**(n-a)*E*Y**a*J)
                checks+=1
# A gauge event blocks the error in the same-slice model; its actual
# normalized spectral weight, not counting measure, bounds both budgets.
for n,a,q in product(range(2,8),range(1,7),(F(1,4),F(1,2),F(3,4))):
    if a>=n: continue
    T=s.diag(1,q,q*q)
    Z=s.trace(T**n)
    E=s.diag(F(1,7),0,2)
    J=s.Matrix(3,3,[r.randrange(-3,4) for _ in range(9)])
    w=s.trace(T**n*s.diag(0,0,1))/Z
    m2=max(s.trace(T**n*J.T*J)/Z,s.trace(T**n*J*J.T)/Z)
    assert s.trace(T**n*E.T*E)/Z <= F(1,49)+4*w
    val=s.trace(T**(n-a)*E*T**a*J)/Z
    assert val*val <= m2*(F(1,49)+4*w)
    checks+=2

def mul(a,b):
    w,x,y,z=a
    v,p,q,t=b
    return (w*v-x*p-y*q-z*t,w*p+v*x+y*t-z*q,w*q+v*y+z*p-x*t,w*t+v*z+x*q-y*p)
adj=lambda a:4*a[0]*a[0]-1
conj=lambda a:(a[0],*[-x for x in a[1:]])
base=[(F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0),(F(1),0,0,0)]
for Q,R in product(base,repeat=2):
    C=conj(R)
    P=mul(Q,R)
    assert sum(a*b for a,b in zip(Q,C))==P[0]
    assert 1-P[0]**2<=2*(1-P[0])
    # Average six axial increments, a discrete isotropic fixture for
    # exact adjoint scalar convolution, distinct from the Wilson law.
    for u,v in ((F(3,5),F(4,5)),(F(5,13),F(12,13))):
        noise=[(u,*[sgn*v if j==k else 0 for j in range(3)])
               for sgn in (-1,1) for k in range(3)]
        out=sum(adj(mul(p,P)) for p in noise)/6
        assert out==adj(noise[0])/3*adj(P)
        checks+=1
    checks+=2
# SU(2) generator derivative of the adjoint character at each
# native P, differentiating in two parameters via their sum.
for P in base:
    q,w1,w2,w3=P
    value=0
    for w in (w1,w2,w3):
        # q(u) = q cos(u/2) - w sin(u/2)
        value+=2*(F(w)**2-F(q)**2)
        checks+=1
    assert value==-2*adj(P)
    checks+=1
print(f"PASS: {checks} exact native polar-slot, event-budget and adjoint-terminal checks")
