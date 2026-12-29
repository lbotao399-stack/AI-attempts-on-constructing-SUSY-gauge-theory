"""Finite exact local same-chirality pair profile algebra only.
Not a proof of the actual sharp mass response or any probability bound.
"""
from sympy import Matrix,eye,zeros,diag,Rational,kronecker_product
J2=Matrix([[0,1],[-1,0]])
J=kronecker_product(diag(1,1,-1,-1),J2)
checks=0

def eq(x,y):
 global checks
 assert x==y,(x,y);checks+=1

def hs2(x):return sum(z*z for z in x)
for n in range(1,9):
 K0=zeros(4)
 for i in range(2):
  a=Rational(n+i+2,n+4);b=Rational(i+1,n+1)
  K0[i,i]=K0[i+2,i+2]=a;K0[i,i+2]=b;K0[i+2,i]=-b
 K=kronecker_product(K0,eye(2));I=eye(8)
 B0=Matrix([[Rational(1,3),Rational(1,4),0,0],[0,0,Rational(1,5),Rational(1,3)]])
 B=kronecker_product(B0,eye(2));KA=(K.inv()+B.T*B).inv()
 for i in range(4):
  V=kronecker_product(eye(4)[i:i+1,:],eye(2));H=V*KA*V.T;d=H[0,0];eq(H,d*eye(2));assert d>=0;checks+=1
  for alpha in (Rational(1,10),Rational(1),Rational(7),Rational(101)):
   C=eye(2)+alpha*H;KP=(KA.inv()+alpha*V.T*V).inv();eq(C.det(),(1+alpha*d)**2)
   eq(V*KA,(1+alpha*d)*V*KP)
   eq(KA-KP, alpha/(1+alpha*d)*KA*V.T*V*KA)
   eq(alpha*hs2(V*KA)/(1+alpha*d), alpha*(1+alpha*d)*hs2(V*KP))
   eq((KP*J).T,-KP*J)
print(f'{checks} exact rational same-chirality paired local positive strength, determinant and Woodbury algebra checks passed.')
