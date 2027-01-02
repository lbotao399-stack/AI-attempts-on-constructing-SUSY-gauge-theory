#!/usr/bin/env python3
"""Diagnostic of clipped lifted transport error and pre-ratio two-list constants.
The finite test involution is an exactly involutive trigonometric toy, not the
native overlap Fourier symbol (the latter is sourced in Bands (5)).
"""
import math
import numpy as np
from itertools import product, permutations
from fractions import Fraction as F
from random import Random
rng=Random(20270102)
n=3
sites=list(product(range(n),repeat=2)); ix={x:i for i,x in enumerate(sites)}
eX=np.array([[0,1],[1,0]],complex)
eY=np.array([[0,-1j],[1j,0]],complex)
eZ=np.array([[1,0],[0,-1]],complex)
coeff={}
for i,j in product([-1,1],repeat=2):
    coeff[i,j]=eZ/4+i*eY/(4j)
for j in [-1,1]: coeff[0,j]=-j*eX/(2j)
# Python complex 4j,2j literal imaginary units; p-symbol norm 1.
for a,b in [(0,0),(.2,.7),(1.2,-.31)]:
    m=sum(v*np.exp(1j*(a*x+b*y)) for (x,y),v in coeff.items())
    assert np.linalg.norm(m@m-np.eye(2))<1e-12
I=np.eye(3)
def rndrot(theta=None):
    a=np.array([rng.gauss(0,1) for _ in range(3)]);a/=np.linalg.norm(a)
    if theta is None:theta=rng.uniform(-math.pi,math.pi)
    K=np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]])
    return I+math.sin(theta)*K+(1-math.cos(theta))*(K@K)
def tpath(links,x,z,order):
    now=list(x);P=I.copy()
    for axis in order:
        step=1 if z[axis]>=0 else -1
        for _ in range(abs(z[axis])):
            if step>0:
                P=P@links[tuple(v%n for v in now),axis];now[axis]+=1
            else:
                now[axis]-=1;P=P@links[tuple(v%n for v in now),axis].T
    # literal AP sign in axis 0
    P*=(-1)**(now[0]//n-x[0]//n)
    return P,tuple(v%n for v in now)
orders=list(permutations(range(2)))
def paths(links,x,z):
    return [tpath(links,x,z,o) for o in orders]
def blocksum(A):
    return max(sum(np.linalg.norm(A[6*i:6*i+6,6*j:6*j+6],2)
                   for j in range(len(sites))) for i in range(len(sites)))
def cutoff(v,m):
    a=np.linalg.norm(v)
    if a<=m:return v
    if a>=2*m:return np.zeros_like(v)
    # continuous radial test profile, identical plateau/support and bound;
    # production smooth radial profile is original Integrand §2.
    return v*(2-a/m)
eta=1e-5; C=4
# explicit finite toy unweighted complete path-pair bound.
l=lambda z:sum(abs(x) for x in z)
K0=sum(np.linalg.norm(v,2) for v in coeff.values())
K2=sum(np.linalg.norm(v,2)*(1+l(z))**2 for z,v in coeff.items())
C0=2*C*K2*K2
assert C0*eta < .5
tests=0
for kind in ["flat","weak","rough"]:
    for trial in range(4):
        links={(x,a):(I if kind=="flat" else rndrot(eta/100) if kind=="weak" else rndrot()) for x in sites for a in range(2)}
        N=6*len(sites);B=np.zeros((N,N),complex);E=np.zeros_like(B)
        for x in sites:
            i=ix[x]
            for z,b in coeff.items():
                for P,y in paths(links,x,z):
                    B[6*i:6*i+6,6*ix[y]:6*ix[y]+6]+=np.kron(b,P)/2
                for w,c in coeff.items():
                    zw=tuple(a+b for a,b in zip(z,w)); direct,v=tpath(links,x,zw,orders[0])
                    for P,y in paths(links,x,z):
                        for Q,zz in paths(links,y,w):
                            assert zz==v
                            delta=P@Q-direct
                            limit=C*eta*(1+l(z)+l(w))**2
                            if kind in ["flat","weak"]:assert np.linalg.norm(delta)<limit+1e-12
                            E[6*i:6*i+6,6*ix[v]:6*ix[v]+6]+=np.kron(b@c,cutoff(delta,limit))/4
        assert blocksum(B)<=K0+1e-12
        assert max(blocksum(E),blocksum(E.T.conj()))<=C0*eta+1e-12
        if kind in ["flat","weak"]:assert np.linalg.norm(E-(B@B-np.eye(N)))<1e-10
        S=np.eye(N,dtype=complex);p=np.eye(N,dtype=complex);c=1.
        for k in range(1,16):
            p=p@E;c*=(-.5-(k-1))/k;S+=c*p
        Ext=B@S;Ext=(Ext+Ext.T.conj())/2
        P=(np.eye(N)+Ext)/2
        bound=(1+math.sqrt(2)*K0)/2
        assert max(blocksum(P),blocksum(np.eye(N)-P))<bound+1e-9
        if kind in ["flat","weak"]:
            assert np.linalg.norm(P@P-P)<1e-8
        tests+=1
# Exact decoration weight cancellation for any number of disjoint send/accepts.
for q in range(1,10):
    for p in range(q//2+1):
        h=F(17);u=F(5,13);b=F(3)
        assert (b/(u*h*h))**p*u**p == (b/(h*h))**p
print(f"PASS: {tests} transported involution clipped-error/row/column diagnostic arrays, {sum(q//2+1 for q in range(1,10))} exact send/accept cancellation tests")
