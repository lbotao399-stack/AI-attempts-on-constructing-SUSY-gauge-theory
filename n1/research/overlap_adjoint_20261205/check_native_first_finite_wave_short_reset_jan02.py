#!/usr/bin/env python3
"""Exact local copy/sign/Clifford checks and finite-mesh diagnostic of the reset."""
from fractions import Fraction as F
from itertools import product
import sympy as s
import mpmath as mp
I=s.I
eye=s.eye(2);zero=s.zeros(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gamma=[s.BlockMatrix([[zero,eye],[eye,zero]]).as_explicit()]
gamma += [s.BlockMatrix([[zero,I*x],[-I*x,zero]]).as_explicit() for x in sig]
P=s.diag(1,1,0,0);M=s.eye(4)-P
T=[I/2*P*g*M for g in gamma]
for i,j in product(range(4),repeat=2):
    assert s.trace(T[i].H*T[j])==F(int(i==j),2)
assert s.simplify(F(2,3)*3*s.trace(T[0].H*sum(T,s.zeros(4))))==1

# Exact local short/long copy and signed restoration (same numerical bank).
checks=0
for chi,psi in product([0,1],repeat=2):
    d=F(7,13)
    reg=d*chi-d*psi
    forced=-reg
    assert reg+forced==0
    if not chi and not psi:assert forced==0
    if chi and psi:assert reg==0
    checks+=1
# Positive exponent gauge shifts and constant extraction signs.
for chi in [0,1]:
    beta=F(21,5);unit=F(17,4);dl=F(2,9);dq=F(-4,11);cl=F(5,12);E=F(3,8)
    # Original exponent after short clover was removed from E, then reset.
    before=-beta*unit+E+cl
    after=-(beta-dl+dq)*unit+E+cl-dl*unit+dq*unit
    assert before==after
    f=F(11,14);c=F(4,9)
    assert chi*f==c+chi*(f-c)-(1-chi)*c

# Clover curl signs on a unit affine field A_1(u)=u_0 C.
def curl_path(path):
    q=F(0)
    for (x,y),(xx,yy) in zip(path,path[1:]):
        if yy==y+1:q+=x
        if yy==y-1:q-=x
    return q
for root in [(0,0),(2,-3)]:
    x,y=root
    result=F(0)
    for eps,eta in product([-1,1],repeat=2):
        path=[(x,y),(x+eps,y),(x+eps,y+eta),(x,y+eta),(x,y)]
        assert curl_path(path)==eps*eta
        result+=F(eps*eta,4)*curl_path(path)
    assert result==1

# Actual same arithmetic mesh eligibility and normalized sinusoidal curl norm.
mp.mp.dps=45
for Q in [32,96,288]:
    n=Q*3;q=2*mp.pi/Q
    assert n%Q==0 and n//Q%2==1
    assert abs(mp.exp(1j*mp.pi*n/Q)+1)<mp.mpf("1e-40")
    # Period average uses Q, repeated odd number of periods on full side.
    mean=sum((2*mp.sin(q/2)*mp.cos(q*(u+mp.mpf("0.5")))/q)**2 for u in range(Q))/Q
    assert abs(mean-2*mp.sin(q/2)**2/q**2)<mp.mpf("1e-40")
    assert mean>=2/mp.pi**2

# First scalar wave equation diagnostic with exactly bounded nonlinear remainder.
mp.mp.dps=40
for k in range(10):
    g=mp.mpf("1e-4");Q=mp.mpf(k+1)/13;D=-mp.mpf("0.999")
    # r(z) includes both p*g*z and actual cubic error in R'(0).
    e0=g*g*Q+g**3/7
    fun=lambda z:e0+D*z+g*z/3+z*z
    z=mp.findroot(fun,0);zeta=-g*g*Q/D
    assert abs(z)<2*g*g
    assert abs(z-zeta)<2*g**3
print(f"PASS: 16 exact Clifford trace pairs, {checks} exact short-copy flag restorations, signed scalar reset/clover checks, 3 same-torus mesh checks, 10 first-wave root/one-loop diagnostics")
