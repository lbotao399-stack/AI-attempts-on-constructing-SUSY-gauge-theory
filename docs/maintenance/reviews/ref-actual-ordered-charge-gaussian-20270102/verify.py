import sympy as s
from functools import lru_cache
from itertools import product
R=s.Rational
def add(a,b):
 c=dict(a)
 for k,v in b.items():c[k]=c.get(k,0)+v
 return {k:v for k,v in c.items() if v}
def mul(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   c[i|j]=c.get(i|j,0)+x*y*sign
 return {k:v for k,v in c.items() if v}
def expquad(A):
 n=A.rows;q={(1<<i)|(1<<j):A[i,j] for i in range(n) for j in range(i+1,n) if A[i,j]}
 p={0:R(1)};tot=p
 for k in range(1,n//2+1):
  p=mul(p,q);tot=add(tot,{i:x/s.factorial(k) for i,x in p.items()})
 return tot
def wick_poly(P,K):
 @lru_cache(None)
 def w(I):
  if not I:return {0:R(1)}
  ret=mul({1<<I[0]:R(1)},w(I[1:]))
  for j in range(1,len(I)):
   a=(-1)**(j-1)*K[I[0],I[j]]
   ret=add(ret,{i:a*x for i,x in w(I[1:j]+I[j+1:]).items()})
  return ret
 ret={}
 for i,x in P.items():
  ret=add(ret,{j:x*z for j,z in w(tuple(k for k in range(K.rows) if i>>k&1)).items()})
 return ret
def skew(n,vals): return s.Matrix(n,n,lambda i,j: vals.get((i,j),0) if i<j else -vals.get((j,i),0))
nchecks=0
for n in (2,4,6):
 for seed in range(40):
  A=skew(n,{(i,j):R(((i+1)*13+(j+1)*7+seed*3)%9-4,50) for i in range(n) for j in range(i+1,n)})
  K=skew(n,{(i,j):R(((i+1)*5+(j+1)*11+seed*4)%7-3,9) for i in range(n) for j in range(i+1,n)})
  F=s.eye(n)-K*A
  f=F.det()
  assert f>0
  scale=s.sqrt(f)
  assert scale.is_Rational
  B=A*F.inv()
  assert B.T==-B
  lhs=wick_poly(expquad(A),K);rhs={i:scale*x for i,x in expquad(B).items()}
  assert lhs==rhs,(n,seed,lhs,rhs)
  nchecks+=1
# actual charge blocks: pair K cross creation/removal, A same-type; trace odd zero
for seed in range(30):
 n=8
 A=skew(n,{(i,j):R(i*j+seed+1,37) for i in range(n) for j in range(i+1,n) if i%2==j%2})
 K=skew(n,{(i,j):R(i-j+seed,43) for i in range(n) for j in range(i+1,n) if i%2!=j%2})
 for k in (1,3,5):assert s.trace((K*A)**k)==0
 nchecks+=1
print(nchecks,'exact finite oriented Grassmann Gaussian and same-type charge checks; PASS')
