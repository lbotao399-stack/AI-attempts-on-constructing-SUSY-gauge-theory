"""Finite exact forward-Woodbury source algebra; not a lattice probability result."""
from sympy import Matrix,eye,zeros,diag,Rational,kronecker_product
from itertools import combinations
J2=Matrix([[0,1],[-1,0]]);J=kronecker_product(diag(1,1,-1,-1),J2)
checks=0

def eq(x,y):
 global checks
 assert x==y;checks+=1

def psd(x):
 global checks
 assert x==x.T
 for k in range(1,x.rows+1):
  for inds in combinations(range(x.rows),k):assert x.extract(inds,inds).det()>=0;checks+=1

for seed in range(1,8):
 K0=zeros(4)
 for i in range(2):
  a=Rational(seed+i+1,seed+3);b=Rational(i+2,seed+2)
  K0[i,i]=K0[i+2,i+2]=a;K0[i,i+2]=b;K0[i+2,i]=-b
 K=kronecker_product(K0,eye(2));I=eye(8)
 B=kronecker_product(Matrix([[Rational(1,3),0,0,0],[0,0,0,Rational(1,4)]]),eye(2));KA=(K.inv()+B.T*B).inv()
 for cols in ((0,2),(0,1,2),(0,1,2,3)):
  W=kronecker_product(eye(4)[list(cols),:],eye(2));alpha=Rational(1,seed+len(cols));Id=eye(W.rows)
  C=(Id+alpha*W*KA*W.T).inv();KP=(KA.inv()+alpha*W.T*W).inv()
  eq(KA-KP, alpha*KA*W.T*C*W*KA)
  psd(Id-C*C.T)
  G=alpha*W*KP*W.T
  psd((G+G.T)/2-G*G.T)
  eq(G,Id-C)
print(f'{checks} exact rational sparse-positive-profile forward Woodbury and local observed contraction checks passed.')
