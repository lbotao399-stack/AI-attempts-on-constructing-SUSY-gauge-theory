#!/usr/bin/env python3
"""Exact noncommuting discrete difference cancellation and higher P checks."""
from random import Random
from fractions import Fraction as F
import sympy as s
rng=Random(20270102)
N=11
n=0
for _ in range(12):
    mat=lambda:s.Matrix(2,2,lambda i,j:s.Rational(rng.randrange(-4,5),7))
    A=[mat() for i in range(N)];B=[mat() for i in range(N)]
    J=mat()
    for z in range(-5,6):
        # T_z−1−z∇ = signed two-step telescopes; formula uses + coefficients in 1D.
        if z>=0: shifts=[j for i in range(z) for j in range(i)]
        else: shifts=[-j for i in range(1,-z+1) for j in range(1,i+1)]
        diff=lambda x:B[(x+1)%N]-B[x%N]
        for x in range(N):
            raw=B[(x+z)%N]-B[x]-z*diff(x)
            rhs=sum((diff(x+j+1)-diff(x+j) for j in shifts),s.zeros(2))
            assert raw==rhs
        raw=sum((A[x]*J*(B[(x+z)%N]-B[x]-z*diff(x)) for x in range(N)),s.zeros(2))
        byparts=sum(((A[(x-1)%N]-A[x])*J*diff(x+j) for j in shifts for x in range(N)),s.zeros(2))
        assert raw==byparts
        n+=1
# Actual moment algebra in the |z|>L split, not tests of native free-end decay.
q=0
for P in [2,3,5,7,10]:
    for L in [3,9,27,81]:
        for z in [L+1,2*L,7*L,100*L]:
            lhs=L*(1+F(z,L))**P+L+z
            rhs=(2**P+2)*F((1+z)**P,L)
            assert lhs<=rhs
            q+=1
# Long cover cost: L^5≤n^15 for n^3≥L, coefficient budget from exp−pn.
for L in range(3,300):
    n0=1
    while n0**3<L:n0+=1
    assert L**5<=n0**15
print(f"PASS: {n} exact noncommuting discrete telescopes/integration-by-parts ({n*N} local shifts), {q} exact higher-P long-shift inequalities, 297 long-cover exponents")
