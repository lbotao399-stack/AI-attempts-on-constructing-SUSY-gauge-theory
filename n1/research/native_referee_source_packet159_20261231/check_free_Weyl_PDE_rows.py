#!/usr/bin/env python3
# Off-shell constant coefficient row spaces: literal old WvSymbol curvature
# and gamma matrices. Compare Maxwell+Bianchi with Weyl-divergence, then
# finite arbitrary-order jet quotient dimensions follow from index symmetry.
import sympy as s
from itertools import combinations
I=s.I
p=s.symbols('p0:4')
g=[s.Matrix(v) for v in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
D=sum((v*M for v,M in zip(p,g)),s.zeros(4)); eps=s.Matrix([[0,1],[-1,0]])
K=(D[:2,2:]*eps/2).applyfunc(s.expand)
assert D[2:,:2]==2*K.T*eps and D[:2,2:]==-2*K*eps
# Six independent curvature-helicity coordinates from literal WvSymbol.
a,b,c,d,e,f=s.symbols('L00 L01 L11 R00 R01 R11')
L=s.Matrix([[a,b],[b,c]]); R=s.Matrix([[d,e],[e,f]])
x=[-2*I*(b+e),a+c+d+f,-I*(a-c-d+f),I*(a-c+d-f),a+c-d-f,2*I*(b-e)]
T=s.Matrix(x).jacobian([a,b,c,d,e,f]); assert T.det()!=0
F=s.zeros(4)
for v,(j,k) in zip(x,combinations(range(4),2)): F[j,k]=v; F[k,j]=-v
Max=[sum(p[i]*F[i,j] for i in range(4)) for j in range(4)]
Bia=[p[i]*F[j,k]+p[j]*F[k,i]+p[k]*F[i,j] for i,j,k in combinations(range(4),3)]
Weyl=list(K.T*eps*L)+list(-K*eps*R)
vars=[u*v for u in p for v in [a,b,c,d,e,f]]
def rows(vals):
 return s.Matrix([[s.expand(y).coeff(u).coeff(v) for u in p for v in [a,b,c,d,e,f]] for y in vals])
A=rows(Max+Bia); B=rows(Weyl)
assert A.rank()==B.rank()==A.col_join(B).rank()==8
# exact invertible constant change of rows
J=list(A.rref()[1]); U=B[:,J]*A[:,J].inv(); assert U*A==B and U.det()!=0
# Dirac rows literal block identity; derivative vector->K as invertible map.
Tk=s.Matrix(list(K)).jacobian(p); assert Tk.det()!=0
print('PASS exact arbitrary differential-symbol row spaces rank8; Maxwell+Bianchi ↔ chiral symmetric spinor divergences. det curvature frame =',T.det(),'det d-frame =',Tk.det(),'det rows =',U.det())
print('row transform B=U A:',U)
