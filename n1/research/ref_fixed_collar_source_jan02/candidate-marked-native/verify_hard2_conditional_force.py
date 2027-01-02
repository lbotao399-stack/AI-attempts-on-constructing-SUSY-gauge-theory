"""Exact rational Wick/implicit derivative check for the conditional score."""
from itertools import product,permutations
from functools import lru_cache
import sympy as s
import random
random.seed(330)
Ntest=0
for n in (2,3,4):
 for k in range(16):
  A=s.Matrix(n,n,lambda i,j: random.randrange(-2,3));H=A.T*A+s.eye(n);S=H.inv()
  T={}
  for i,j,l in product(range(n),repeat=3):
   if (i,j,l) not in T:
    p=random.randrange(-3,4)
    for v in permutations((i,j,l)):T[v]=p
  t=s.Matrix([sum(T[i,j,l]*S[j,l] for j,l in product(range(n),repeat=2)) for i in range(n)])
  @lru_cache(None)
  def Wick(w):
   if not w:return s.Integer(1)
   if len(w)%2:return s.Integer(0)
   return sum(S[w[0],w[j]]*Wick(w[1:j]+w[j+1:]) for j in range(1,len(w)))
  for i in range(n):
   a=-sum(T[j,k,l]*Wick((i,j,k,l))/6 for j,k,l in product(range(n),repeat=3))
   assert a==-(S*t)[i]/2
   for j in range(n):
    assert sum(T[k,l,p]*Wick((i,j,k,l,p)) for k,l,p in product(range(n),repeat=3))==0
  r=s.Matrix([random.randrange(-3,4) for _ in range(n)])
  C=s.Matrix(n,n,lambda i,j:random.randrange(-3,4));B=C+C.T
  drift=-S*r
  dH=B+s.Matrix(n,n,lambda i,j:sum(T[i,j,k]*drift[k] for k in range(n)))
  assert (r.T*S*t)[0]/2-s.trace(S*B)/2==-s.trace(S*dH)/2
  # Linear x quadratic centered Gaussian covariance is exactly zero.
  for i in range(n):
   assert sum(B[j,k]*Wick((i,j,k)) for j,k in product(range(n),repeat=2))==0
  Ntest+=1
print("PASS",Ntest,"exact SPD rational cubic mean, second moment parity, full implicit Hessian score and centered odd derivative checks")
