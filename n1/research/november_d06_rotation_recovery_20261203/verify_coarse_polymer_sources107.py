#!/usr/bin/env python3
"""Finite exact source-stack and root-animal/occupancy accounting; not an interacting simulation."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random
import sympy as S

# Every positive all-set bound yields the exact binomial occupancy generating bound.
count=0
for n in range(1,13):
    for p,z in [(F(1,7),F(5,3)),(F(2,9),F(1,1)),(F(0),F(3,1))]:
        lhs=sum(F(comb(n,k))*p**k*(z-1)**k for k in range(n+1))
        assert lhs==(1+p*(z-1))**n
        for k in range(n+1):
            assert sum(F(comb(n,j))*p**j*(z-1)**j for j in range(k,n+1))<=lhs
            count+=1
    for nnoise in range(n+1):
        # All guard assignments are represented exactly once.
        assert sum(comb(nnoise,a)*F(1,19)**a*F(2,17)**(nnoise-a) for a in range(nnoise+1))==(F(1,19)+F(2,17))**nnoise
nb=0
for x in range(0,101):
    for k in range(0,101):
        v=sum((-1)**j*comb(x,j) for j in range(k+1))
        assert abs(int(x==0)-v)<=comb(x,k+1)
        if x>=1: assert v==(-1)**k*comb(x-1,k)
        nb+=1
# Even contact source weight is the positive even sub-sum of the binomial expansion.
for k in range(1,21):
    a,b=F(37,5),F(9,11)
    assert sum(comb(2*k,2*l)*a**(2*k-2*l)*b**(2*l) for l in range(k+1))<= (a+b)**(2*k)

# Test the actual r=3^{-1/2} with exact radical arithmetic. Nontrivial charge-preserving
# coisometry followed by two rotations, all site-counting row norms.
r=S.sqrt(3)/3
J=S.Matrix([[0,1],[-1,0]])
J4=S.diag(J,J)
Q1=S.Matrix([[S.Rational(3,5),0,S.Rational(4,5),0],[0,S.Rational(3,5),0,S.Rational(4,5)]])
Q2=S.Matrix([[S.Rational(5,13),-S.Rational(12,13)],[S.Rational(12,13),S.Rational(5,13)]])
Q3=S.Matrix([[S.Rational(7,25),-S.Rational(24,25)],[S.Rational(24,25),S.Rational(7,25)]])
Qs=[Q1,Q2,Q3]; sizes=[4,2,2,2]; offsets=[0,4,6,8]
for i,Q in enumerate(Qs):
    assert Q*Q.T==S.eye(2)
    assert Q*(J4 if i==0 else J)*Q.T==J
A=S.zeros(10,4);A[:4,:]=S.eye(4)
B=S.zeros(10,6)
for lev,Q in enumerate(Qs,1):
    o=offsets[lev]; p=offsets[lev-1]
    A[o:o+2,:]=r*Q*A[p:p+sizes[lev-1],:]
    B[o:o+2,:]=r*Q*B[p:p+sizes[lev-1],:]
    B[o:o+2,2*(lev-1):2*lev]=S.eye(2)
A=A.applyfunc(S.expand);B=B.applyfunc(S.expand)
assert (A.T*A).trace()==S.Rational(4)+2*(S.Rational(1,3)+S.Rational(1,9)+S.Rational(1,27))
for lev in range(1,4):
    o=offsets[lev]
    G=(B*S.diag(J/3,J/3,J/3)*B.T).applyfunc(S.expand)
    assert G[o:o+2,o:o+2]==(1-S.Rational(1,3)**lev)*J/2
# Finite exact determinant / Pfaffian expansion over all picked Gaussian noise legs.
H=(A*S.diag(J*2,J*3)*A.T).applyfunc(S.expand)
G=(B*S.diag(J/3,J/3,J/3)*B.T).applyfunc(S.expand)
assert H.T==-H and G.T==-G
from functools import lru_cache
@lru_cache(None)
def pf(which, inds):
    M={'H':H,'G':G,'W':H+G}[which]
    if not inds:return S.Integer(1)
    if len(inds)%2:return S.Integer(0)
    res=S.Integer(0)
    for j in range(1,len(inds)):
        res+=(-1)**(j+1)*M[inds[0],inds[j]]*pf(which,inds[1:j]+inds[j+1:])
    return S.expand(res)
ng=0
rng=Random(107)
for k in range(1,6):
    sets=list(combinations(range(10),2*k)); rng.shuffle(sets)
    for inds in sets[:min(28,len(sets))]:
        rhs=S.Integer(0)
        for l in range(k+1):
            for pos in combinations(range(2*k),2*l):
                ip=tuple(inds[j] for j in pos); rest=tuple(inds[j] for j in range(2*k) if j not in pos)
                swaps=sum(1 for i in pos for j in range(2*k) if j not in pos and i<j)
                rhs+=(-1)**swaps*pf('G',ip)*pf('H',rest)
        assert S.expand(rhs-pf('W',inds))==0
        ng+=1
# A duplicated exact source row has antisymmetric zero independent of the split.
for i in range(10):assert pf('W',(i,i))==0
print(f'PASS {count} all-set occupancy finite expansions; {nb} exact Bonferroni projector bounds; 20 even-source weights; {ng} exact signed mixed-stack Pfaffian expansions and 10 repeated-row vanishings; exact per-level contact covariances, coisometry and charge transport.')
