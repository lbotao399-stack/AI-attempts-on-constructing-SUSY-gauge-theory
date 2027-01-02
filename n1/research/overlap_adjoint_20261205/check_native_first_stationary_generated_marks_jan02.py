#!/usr/bin/env python3
"""Exact finite jet and torus-circulation diagnostics plus rooted log replay."""
import sympy as s
import mpmath as mp
from random import Random
rng=Random(20270102)
F=s.Rational
n=3
for _ in range(24):
    M=s.Matrix(n,n,lambda i,j:F(rng.randrange(-4,5),5))
    Z0=M.T*M+s.eye(n)
    Z1=s.Matrix(n,n,lambda i,j:F(rng.randrange(-3,4),7));Z1=Z1+Z1.T
    Z2=s.Matrix(n,n,lambda i,j:F(rng.randrange(-3,4),9));Z2=Z2+Z2.T
    W0=Z0.inv();W1=-W0*Z1*W0
    W2=W0*Z1*W0*Z1*W0-W0*Z2*W0
    assert Z0*W0==s.eye(n)
    assert Z0*W1+Z1*W0==s.zeros(n)
    assert Z0*W2+Z1*W1+Z2*W0==s.zeros(n)
    # exact ordered jet of an arbitrary marked matrix product through one inverse
    A=[s.Matrix(n,n,lambda i,j:F(rng.randrange(-3,4),8)) for k in range(3)]
    B=[s.Matrix(n,n,lambda i,j:F(rng.randrange(-3,4),8)) for k in range(3)]
    t=s.symbols("t");W=[W0,W1,W2]
    p=lambda L:sum((L[k]*t**k for k in range(3)),s.zeros(n))
    actual=(p(A)*p(W)*p(B)).applyfunc(s.expand)
    for k in range(3):
        jet=sum((A[i]*W[j]*B[l] for i in range(k+1) for j in range(k-i+1) for l in [k-i-j]),s.zeros(n))
        assert jet==actual.applyfunc(lambda z:z.coeff(t,k))

# Matrix logarithm diagonal-rooted tests on noncommuting actual jet samples.
mp.mp.dps=65
def logmat(Z):
    vals,V=mp.eigsy(Z)
    return V*mp.diag([mp.log(z) for z in vals])*V.T
from functools import lru_cache
@lru_cache(None)
def integ(ds):return mp.quad(lambda u:1/mp.fprod(d+u for d in ds),[0,1,mp.inf])
logcount=0
for k in range(6):
    Z0=mp.diag([1,2,4])
    Z1=mp.matrix([[mp.mpf(rng.randrange(-3,4))/7 for j in range(3)] for i in range(3)])
    Z1=(Z1+Z1.T)/2
    Z2=mp.matrix([[mp.mpf(rng.randrange(-3,4))/8 for j in range(3)] for i in range(3)])
    Z2=(Z2+Z2.T)/2
    ds=[1,2,4]
    L1=mp.matrix([[Z1[i,j]*integ(tuple(sorted([ds[i],ds[j]]))) for j in range(3)] for i in range(3)])
    L2=mp.matrix([[Z2[i,j]*integ(tuple(sorted([ds[i],ds[j]])))-sum(Z1[i,k]*Z1[k,j]*integ(tuple(sorted([ds[i],ds[k],ds[j]]))) for k in range(3)) for j in range(3)] for i in range(3)])
    h=mp.mpf("1e-12")
    lp=logmat(Z0+h*Z1+h*h*Z2);lm=logmat(Z0-h*Z1+h*h*Z2);l0=logmat(Z0)
    assert mp.norm((lp-lm)/(2*h)-L1)<mp.mpf("1e-20")
    assert mp.norm((lp+lm-2*l0)/(2*h*h)-L2)<mp.mpf("1e-18")
    wi=Z0**-1
    tr=lambda X:sum(X[i,i] for i in range(3))
    assert abs(tr(L1)-tr(wi*Z1))<mp.mpf("1e-50")
    assert abs(tr(L2)-tr(wi*Z2-wi*Z1*wi*Z1/2))<mp.mpf("1e-50")
    logcount+=1
# Negative control: cyclic trace jet is not the local diagonal log jet.
Z0=mp.diag([1,2]);Z1=mp.matrix([[0,1],[1,0]])
diag0=-mp.quad(lambda u:1/(1+u)**2/(2+u),[0,mp.inf])
wrong=-(Z0**-1*Z1*Z0**-1*Z1/2)[0,0]
assert abs(diag0-wrong)>mp.mpf(".01")

# Exact axial loop-to-plaquette/winding conversion on a torus grid.
paths=0
for side in [3,4,5]:
    for trial in range(10):
        ax={(x,y):F(rng.randrange(-5,6)) for x in range(side) for y in range(side)}
        ay={(x,y):F(rng.randrange(-5,6)) for x in range(side) for y in range(side)}
        def curl(x,y):return ax[x,y]+ay[(x+1)%side,y]-ax[x,(y+1)%side]-ay[x,y]
        def phi(x,y):return sum(ax[i,0] for i in range(x))+sum(ay[x,j] for j in range(y))
        wx=sum(ax[i,0] for i in range(side));wy=sum(ay[0,j] for j in range(side))
        for x in range(side):
            for y in range(side):
                h=ax[x,y]+phi(x,y)-phi((x+1)%side,y)
                v=ay[x,y]+phi(x,y)-phi(x,(y+1)%side)
                assert h==-sum(curl(x,j) for j in range(y))+(wx if x==side-1 else 0)
                assert v==0 if y<side-1 else v==wy+sum(curl(i,j) for i in range(x) for j in range(side))
                paths+=2
print(f"PASS: 24 exact inverse/ordered marked-product jets, {logcount} rooted log-resolvent numerical checks, {paths} exact torus axial circulations, local cyclic-trace negative control")
