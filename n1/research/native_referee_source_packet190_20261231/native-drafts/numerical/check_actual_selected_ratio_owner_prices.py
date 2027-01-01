from fractions import Fraction as F
from itertools import product
from random import Random
from math import sqrt
R=Random(432)
def mul(A,B):return [[sum(a*b for a,b in zip(x,y)) for y in zip(*B)]for x in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(s,A):return [[s*x for x in row]for row in A]
def eye(n):return [[F(i==j)for j in range(n)]for i in range(n)]
def chain(A,E,i,j,mid):
 return A[i][j] if not mid else -E[i][mid[0]]*chain(A,E,mid[0],j,mid[1:])
checks=0
for n in range(1,5):
 for trial in range(40):
  # rational actual full coefficient positions, not a marginal inverse
  A=[[F(R.randrange(-3,4),7)for j in range(n)]for i in range(n)]
  E=[[F(R.randrange(-2,3),50*n)for j in range(n)]for i in range(n)]
  B=eye(n);S=A
  for k in range(1,5):
   B=mul(B,scale(-1,E))
   T=mul(B,A);S=add(S,T)
   for i,j in product(range(n),repeat=2):
    assert T[i][j]==sum(chain(A,E,i,j,p)for p in product(range(n),repeat=k))
   assert mul(add(eye(n),E),S)==add(A,scale(-1,mul(mul(B,scale(-1,E)),A)))
   # actual absolute half-price endpoint chains, before cancellation
   capE=max(max(sum(sqrt(abs(float(E[i][j])))for j in range(n))for i in range(n)),max(sum(sqrt(abs(float(E[i][j])))for i in range(n))for j in range(n)))
   capA=max(max(sum(sqrt(abs(float(A[i][j])))for j in range(n))for i in range(n)),max(sum(sqrt(abs(float(A[i][j])))for i in range(n))for j in range(n)))
   for i in range(n):
    left=sum(sqrt(abs(float(chain(A,E,i,j,p))))for j in range(n)for p in product(range(n),repeat=k))
    right=sum(sqrt(abs(float(chain(A,E,j,i,p))))for j in range(n)for p in product(range(n),repeat=k))
    assert max(left,right)<=capE**k*capA+1e-9
   checks+=1
# weighted affine already sqrt(w) normalized; check exact weight
for _ in range(300):
 w=[F(1,4),F(3,4)]
 raw=[F(R.randrange(-5,6)),F(R.randrange(-5,6))]
 sq=[F(R.randrange(6)),F(R.randrange(6))]
 weighted=sum(wi*(ri-si)for wi,ri,si in zip(w,raw,sq))
 assert weighted==sum(wi*ri-wi*si for wi,ri,si in zip(w,raw,sq))
 Lh=[max(F(0),si-ri)for ri,si in zip(raw,sq)]
 assert -sum(wi*li for wi,li in zip(w,Lh))<=weighted
 assert sum(wi*li for wi,li in zip(w,Lh))<=max(Lh)
 checks+=1
print('PASS',checks,'exact finite ordered ratio series, unregrouped positive half-price endpoints, once-weighted annular loss')
