import sympy as s
from functools import lru_cache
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
def wick(P,K):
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
N=0
for n,yy in [(4,[1]),(4,[1,3]),(6,[0,3]),(6,[1,3,4]),(6,[0,2,3,5])]:
 xx=[i for i in range(n) if i not in yy];b=len(yy)
 J=s.eye(n)[:,yy];word=sum(1<<i for i in yy)
 for seed in range(15):
  A=skew(n,{(i,j):R(((i+1)*13+(j+1)*7+seed*3)%9-4,50) for i in xx for j in xx if j>i})
  K=skew(n,{(i,j):R(((i+1)*5+(j+1)*11+seed*4)%7-3,9) for i in range(n) for j in range(i+1,n)})
  F=s.eye(n)-K*A;scale=s.sqrt(F.det());assert scale.is_Rational
  B=A*F.inv();E=(s.eye(n)-A*K).inv()*J;D=J.T*F.inv()*K*J
  big=B.row_join(E).col_join((-E.T).row_join(-D))
  assert big.T==-big
  tot=expquad(big);rhs={}
  eta_mask=((1<<b)-1)<<n;sign=(-1)**(b*(b-1)//2)
  for i,x in tot.items():
   if i&eta_mask==eta_mask:rhs[i&((1<<n)-1)]=scale*sign*x
  lhs=wick(mul(expquad(A),{word:R(1)}),K)
  assert lhs==rhs,(n,yy,seed,lhs,rhs)
  Kxx=K.extract(xx,xx);Ax=A.extract(xx,xx);Fxx=Ax*(s.eye(len(xx))-Kxx*Ax).inv()
  Kxy=K.extract(xx,yy);Kyx=K.extract(yy,xx);Kyy=K.extract(yy,yy)
  assert D==Kyy+Kyx*Fxx*Kxy
  assert E.extract(xx,range(b))==Fxx*Kxy
  assert E.extract(yy,range(b))==s.eye(b)
  N+=1
print(N,'exact interleaved ordered external Grassmann Wick and Schur dressing diagnostics; PASS')
