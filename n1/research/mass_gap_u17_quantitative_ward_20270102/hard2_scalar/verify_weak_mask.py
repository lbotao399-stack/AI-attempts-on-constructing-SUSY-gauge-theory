#!/usr/bin/env python3
"""Exact Young/incidence mask algebra and a Gaussian special-case check on the actual hard-two stencil.
This is not a numerical check of the interacting conditional cluster expansion.
"""
from fractions import Fraction as Q
from random import Random
from itertools import product, combinations
from verify_flat_stencil import direct, free
import sympy as sp

rng=Random(20270102)
for _ in range(1000):
    eps=Q(rng.randrange(1,7),rng.randrange(1,7))
    r=Q(rng.randrange(30),17)
    q=[Q(rng.randrange(30),19) for _ in range(rng.randrange(5))]
    lhs=(r+sum(q))**2/2
    rhs=(1+eps)*r*r/2+2*(1+1/eps)*sum(x*x for x in q)
    assert lhs<=rhs
print('PASS 1000 exact rational per-plaquette Young bounds (at most four free links)')

# N=1 exact periodized actual hard-two scalar-color Hessian, not a physical continuum test.
H=sp.Matrix(direct(1).toarray().tolist())
assert H.shape==(45,45)
# Exact Sylvester positivity for H - (1/100) I by fraction-preserving LDL elimination.
def ldl_diagonal(M):
    A=[list(map(sp.Rational,row)) for row in M.tolist()]
    d=[]
    for i in range(len(A)):
        x=A[i][i];assert x>0;d.append(x)
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                A[j][k]-=A[j][i]*A[i][k]/x
    return d
ldl_diagonal(H-sp.eye(45)/100)
C=H.inv();s=sp.Rational(1,1000)
for k in (1,2,4,8,16,30,45):
    J=sorted(rng.sample(range(45),k));Cj=C.extract(J,J)
    M=sp.eye(k)-2*s*Cj
    diag=ldl_diagonal(M);det=sp.prod(diag)
    assert det>=sp.Rational(4,5)**k
    # A link mark has three identical independent colors in this Gaussian special case;
    # E exp(s sum |xi_e|^2) = det^(-3/2) <= (5/4)^(3k/2).
print('PASS exact Gaussian determinant bounds on 7 actual stencil sublists with three color copies')
