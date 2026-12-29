"""Exact algebraic regression: one first inverse and reverse Woodbury profile update.
Finite nested charge-compatible profiles, not actual lattice source moments.
"""
from sympy import Matrix, eye, zeros, diag, Rational, kronecker_product, sqrt
from itertools import combinations
J2=Matrix([[0,1],[-1,0]])
J=kronecker_product(diag(1,1,-1,-1),J2)
checks=0

def eq(x,y):
 global checks
 assert x==y,(x,y); checks+=1

def hs2(x):return sum(v*v for v in x)

for a in range(1,10):
 K0=zeros(4)
 for i in (0,1):
  re=Rational(a+i+1,3);im=Rational(2*i+1,a+2)
  K0[i,i]=K0[i+2,i+2]=re; K0[i,i+2]=im; K0[i+2,i]=-im
 K=kronecker_product(K0,eye(2));I=eye(8)
 B0=Matrix([[Rational(1,a+1),Rational(1,3),0,0],[0,Rational(2,5),0,0],[0,0,Rational(1,a+1),Rational(1,2)],[0,0,0,Rational(1,3)]])
 Bt=kronecker_product(B0,eye(2))
 for k in (1,2,3):
  R0=Matrix([[Rational(k,5),Rational(1,7),0,0],[0,0,Rational(1,4),Rational(k,6)]])
  R=kronecker_product(R0,eye(2));Bs=R*Bt;Ps=Bs.T*Bs;Pt=Bt.T*Bt
  Ks=K-K*Bs.T*(eye(4)+Bs*K*Bs.T).inv()*Bs*K
  G=Bt*Ks*Bt.T;C=I+G
  Kw=Ks-Ks*Bt.T*C.inv()*Bt*Ks
  eq(Kw,(K.inv()+Ps+Pt).inv())
  eq(Bt*Ks,C*Bt*Kw)
  eq(Ks-Kw,Kw*Bt.T*C*Bt*Kw)
  ratio=C.det()
  assert ratio>0 and hs2(Bt*Ks)<=ratio*hs2(Bt*Kw);checks+=1
  eq((J*G).T,-J*G)
  eq((C*J).T,-C*J)
  # Arbitrary fixed rectangular test rows, exact independently paired cell sum.
  f=Matrix(1,8,[Rational(i+1,a+k+2) for i in range(8)])
  g=Matrix(1,8,[Rational((-1)**i*(i+2),a+3) for i in range(8)])
  eq((f*(Ks-Kw)*J*g.T)[0],(f*Kw*Bt.T*C*Bt*Kw*J*g.T)[0])
print(f'{checks} exact rational stronger-profile reverse Woodbury, first-inverse back-transfer, determinant norm and charge checks passed.')
