#!/usr/bin/env python3
"""Exact cyclic f-sum and finite electric relative commutator regression."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import sympy as s
rng=Random(113)
tables={4:[Q(1),Q(0),Q(-1),Q(0)],
        6:[Q(1),Q(1,2),Q(-1,2),Q(-1),Q(-1,2),Q(1,2)]}
clock=0
for n,cos in tables.items():
    for q in [Q(0),Q(1)]+[Q(j,k) for k in range(2,13) for j in range(1,k)]:
        d=(1-q)*(1-q**(n-1))
        for k in range(1,n):
            z=2-2*cos[k]
            den=(1-q)**2+q*z
            F=(1-q**n)*(1-q*q)/den
            # At q=1 there is a constant static weight, not a divided 0/0 here.
            direct=sum((q**t+q**(n-t))*cos[k*t%n] for t in range(n))
            assert direct==F
            d0=min(Q(1,4),z/2)
            assert 0<=F<=4*d/d0
            assert 1-q**n<=2*(1-q**(n-1))
            clock+=1

# Finite Peter-Weyl-like tensor algebra. Basis has exact unequal positive
# electric eigenvalues; relative conjugations are nonselfadjoint. Gauge
# multipliers commute, yet need not commute with the electric factor.
I=s.eye(2)
flip=s.Matrix([[0,1],[1,0]])
kron=s.kronecker_product
E=s.eye(8)
f=[kron(flip,I,I),kron(I,flip,I),kron(I,flip,flip),
   kron(I,I,flip),kron(flip,I,flip)]
supports=[{0},{1},{1,2},{2},{0,2}]
def comm(a,b):return a*b-b*a
def trace(x):return s.trace(x)
def iszero(x):return x==s.zeros(x.rows,x.cols)
def sum_mat(xs):return sum(xs,s.zeros(8))
cases=overlaps=0
for trial in range(24):
    roots=[s.diag(rng.randint(2,8),rng.randint(1,7)) for _ in range(3)]
    Ks=kron(*roots);Ki=Ks.inv();K=Ks*Ks
    A=[Ki*g*Ks for g in f]
    B=[(g+g.T)/2 for g in A]
    C=[(g-g.T)/2 for g in A]
    for x,y in product(range(len(f)),repeat=2):
        if supports[x].isdisjoint(supports[y]):
            assert iszero(comm(B[x],C[y]))
            overlaps+=1
    coeff=[s.Rational(rng.randint(-7,7),rng.randint(1,5)) for _ in f]
    F=sum_mat(c*g for c,g in zip(coeff,f)); AA=Ki*F*Ks
    bb=(AA+AA.T)/2;cc=(AA-AA.T)/2
    R=Ki*comm(F,comm(F,K))*Ki
    assert R==AA*AA+AA.T*AA.T-2*AA*AA.T
    assert R==4*cc*cc+2*comm(bb,cc)
    assert comm(bb,cc)==sum_mat(coeff[x]*coeff[y]*comm(B[x],C[y])
                      for x,y in product(range(len(f)),repeat=2)
                      if not supports[x].isdisjoint(supports[y]))
    # Strictly positive site factor square root commuting with the actual
    # slice multiplication; noncommuting with K.
    M=E+F*F/16
    assert iszero(comm(M,F))
    Y=M*Ks; T=Y*Y.T; X=Y.T*Y
    n=2+trial%4
    Z=trace(T**n)
    assert Z>0 and Z==trace(X**n)
    assert comm(F,comm(F,T))==M*comm(F,comm(F,K))*M
    D0=trace(T**n*F*F)-trace(T**(n-1)*F*T*F)
    t=trace(T**(n-1)*comm(F,comm(F,T)))
    assert t==2*D0==trace(X**n*R)
    assert t>=0
    assert trace(X**n*cc*cc)<=0
    assert t<=2*trace(X**n*comm(bb,cc))
    cases+=1
print(f"PASS: {clock} exact static/null and hard finite-clock pairs; {cases} noncommuting original-placement tensor fixtures; {overlaps} disjoint relative commutator zero controls")
