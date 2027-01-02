from itertools import product
from fractions import Fraction as F
from random import Random
for L,M in [(3,2),(3,3),(5,2)]:
 n=L*M;c=(L-1)//2
 def root(x):return tuple((L*((a+c)//L))%n for a in x)
 def route(x):
  p=root(x);r=[p]
  for j in range(4):
   d=(x[j]+c)%L-c
   for _ in range(abs(d)):
    p=tuple((a+(1 if d>0 else -1))%n if k==j else a for k,a in enumerate(p));r.append(p)
  return r
 for x in product(range(n),repeat=4):
  R=route(x)
  assert R[-1]==x and len(R)-1<=4*c
  for j,p in enumerate(R):
   assert root(p)==root(x) and route(p)==R[:j+1]
R=Random(17)
for _ in range(1000):
 u=F(R.randint(1,10**5),19);v=u*F(R.randint(0,100),50)
 fresh=u*F(R.randint(0,100),100);r=2*v*F(R.randint(0,100),100);lam=F(R.randint(0,100),400)
 assert fresh+lam*r<=2*u
print('PASS actual centered-cell tree all sites on 3 small meshes and 1000 exact original Upsilon adjacent delay tests.')
