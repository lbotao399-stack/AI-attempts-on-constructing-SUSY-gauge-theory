#!/usr/bin/env python3
"""Exact old C tensor frame check for FreeRawRotation.
Matrix proof general via determinant-one identity; rational samples guard
indices, inverse rows and conjugate swap. No interacting source claim."""
import sympy as s
from random import Random
I=s.I
E=s.eye(2); Z=s.zeros(2); eps=s.Matrix([[0,1],[-1,0]])
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
tm=[-I*a for a in pauli]+[E]
gamma=[tm[i].row_join(Z) for i in []] # literal off-diagonal old frame
gamma=[Z.row_join(m).col_join(m.adjugate().row_join(Z)) for m in tm]
C=s.diag(-eps,eps); S=C*gamma[3]
def pRot(A,B):
 return s.Matrix(4,4,lambda i,j:s.simplify(s.trace(tm[i].H*A*tm[j]*B.T)/2))
def D(A,B):return s.diag(A,B.T.inv())
def check(A,B):
 R=pRot(A,B); spin=D(A,B)
 assert R.T*R==s.eye(4) and R.det()==1
 assert spin.T*C*spin==C
 for j in range(4):
  assert spin*gamma[j]*spin.inv()==sum((R[i,j]*gamma[i] for i in range(4)),s.zeros(4))
 assert S*spin.conjugate()*S.inv()==D(B.conjugate(),A.conjugate())
 assert pRot(A.inv(),B.inv())==R.inv()
 assert spin.inv()==s.diag(A.inv(),B.T)
 # old reflection linear action Rf: time minus, swap complex spin factors
 F=s.diag(1,1,1,-1)
 assert F*R.conjugate()*F==pRot(B.conjugate(),A.conjugate())
rng=Random(312)
for _ in range(20):
 def getSL():
  A=E
  for j in range(3):
   a=s.Rational(rng.randint(-3,3),rng.randint(1,3))+I*s.Rational(rng.randint(-2,2),2)
   A=A*s.Matrix([[1,a],[0,1]]) if j%2==0 else A*s.Matrix([[1,0],[a,1]])
  return A.applyfunc(s.expand)
 A,B=getSL(),getSL()
 # simplify exact complex rationals before equality assertions.
 R=pRot(A,B); spin=D(A,B)
 assert (R.T*R).applyfunc(s.simplify)==s.eye(4)
 assert s.simplify(R.det())==1
 assert (spin.T*C*spin).applyfunc(s.simplify)==C
 for j in range(4):
  assert (spin*gamma[j]*spin.inv()-sum((R[i,j]*gamma[i] for i in range(4)),s.zeros(4))).applyfunc(s.simplify)==s.zeros(4)
 assert (S*spin.conjugate()*S.inv()-D(B.conjugate(),A.conjugate())).applyfunc(s.simplify)==s.zeros(4)
 assert (pRot(A.inv(),B.inv())-R.inv()).applyfunc(s.simplify)==s.zeros(4)
 F=s.diag(1,1,1,-1)
 assert (F*R.conjugate()*F-pRot(B.conjugate(),A.conjugate())).applyfunc(s.simplify)==s.zeros(4)
print('PASS20 exact complex SL2×SL2 pairs: old gamma intertwining, C congruence, R orthogonal det1, inverse rows, reflected conjugate spin/vector swap.')
