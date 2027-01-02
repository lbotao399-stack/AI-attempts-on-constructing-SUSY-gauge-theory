#!/usr/bin/env python3
"""Exact literal Clifford/paired Wick checks for the mass/axial ratio."""
from fractions import Fraction as F
from itertools import product
from sympy import Matrix, I, eye, zeros, diag, Rational, trace, simplify
J=Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
G=diag(1,1,-1,-1); C=-J*G
gamma=[Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
       Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
       Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
       Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
Bp=C*(eye(4)+G)/2; Bm=C*(eye(4)-G)/2; A=[C*g*G for g in gamma]
for B in [Bp,Bm]+A: assert B.T==-B
for mu in range(4):
    g=I*gamma[mu]*G/2; gi=-2*I*G*gamma[mu]
    assert g*gi==eye(4) and gi*g==eye(4)
N=0
for x in product(range(-1,2),repeat=4):
    r2=sum(t*t for t in x)
    if not r2: continue
    slash=sum((x[j]*gamma[j] for j in range(4)),zeros(4))
    S=slash*C.inv() # common pi^-2 |x|^-4 removed
    wick=lambda B,D: simplify(Rational(3,2)*trace(B*S*D*S.T))
    assert wick(Bp,Bm)==3*r2
    assert wick(Bp,Bp)==wick(Bm,Bm)==0
    for mu,nu in product(range(4),repeat=2):
        assert wick(A[mu],A[nu])==6*(2*x[mu]*x[nu]-(mu==nu)*r2)
    assert sum(wick(B,B) for B in A)==-12*r2
    # The actual internal derivative of -2i slash k/|k|²; common
    # powers removed. Axial mass-vs-kinetic trace cancels pointwise.
    for mu in range(4):
        d=-2*I*(r2*gamma[mu]-2*x[mu]*slash)
        Y=sum((g*d*g for g in gamma),zeros(4))
        assert simplify(trace(-2*I*G*gamma[mu]*Y*G+2*I*gamma[mu]*Y))==0
    N+=1
# Explicit signed Wick contraction at a separated coordinate, no trace shortcut.
S=gamma[3]*C.inv()
explicit=Rational(3,4)*sum(Bp[i,j]*Bm[k,l]*(-S[i,k]*S[j,l]+S[i,l]*S[j,k]) for i,j,k,l in product(range(4),repeat=4))
assert explicit==3
assert F(101,100)-F(9,5)==-F(79,100)
assert F(101,100)-F(8,5)==-F(59,100)
assert F(101,100)-F(3,2)+F(1,4)==-F(24,100)
assert -4*F(3,-12)==1
print(f'PASS {N} exact integer directions, 16 axial Wick entries and four pointwise pole tests each; source-order cross sign and relative ratio/margins exact.')
