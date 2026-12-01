from itertools import product,combinations
from fractions import Fraction as Q
import sympy as s
I=s.I
p1=s.Matrix([[0,1],[1,0]]);p2=s.Matrix([[0,-I],[I,0]]);p3=s.diag(1,-1)
g=[s.kronecker_product(p3,p2),s.kronecker_product(p1,s.eye(2)),
   s.kronecker_product(p2,s.eye(2)),s.kronecker_product(p3,p1)]
blades=list(combinations(range(4),2))
counts=0
for b,c in product(range(6),repeat=2):
 for i,j in product(range(1,4),repeat=2):
  if i==j:continue
  F=s.zeros(4)
  for h,k in (blades[b],blades[c]):
   F[h,k]+=1;F[k,h]-=1
  G=sum((g[h]*g[k]*F[h,k] for h,k in blades),s.zeros(4))
  assert s.expand(s.trace(g[j]*G*g[i]*G)/4)==2*sum(F[i,k]*F[j,k] for k in range(4))
  counts+=1
for E,w in product((Q(2),Q(3,2),Q(4,3),Q(3,4),Q(1,2)),(Q(1,5),Q(3,7),Q(1))):
 assert (w/E**(-1)-w/E)/2==w*(E-1/E)/2
 counts+=1
from math import factorial
coef=lambda k: ((Q(4,3)-Q(2**k,6))/factorial(k)) if k%2 else Q(0)
assert [coef(k) for k in range(6)]==[0,1,0,0,0,Q(-1,30)]
print(f'{counts} exact shear Clifford/time-shift relations and 6 exact fourth-order stencil coefficients')
