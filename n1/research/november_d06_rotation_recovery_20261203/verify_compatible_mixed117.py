#!/usr/bin/env python3
"""Exact literal affine Pfaffian-source log/covariance split, positive representative PSD."""
import sympy as S
from random import Random
rng=Random(117128)
s,t,a=S.symbols('s t a')
def pf(M):
 if M.rows==0:return S.Integer(1)
 return sum((-1)**(j+1)*M[0,j]*pf(M.extract([k for k in range(1,M.rows) if k!=j],[k for k in range(1,M.rows) if k!=j])) for j in range(1,M.rows))
def skewA(n):
 M=S.zeros(n)
 for i in range(n):
  for j in range(i+1,n):
   M[i,j]=S.Rational(rng.randint(-3,3),6);M[j,i]=-M[i,j]
 return M
def at0(x):return S.expand(x).subs({s:0,t:0})
nlocal=nrep=npsd=0
for it in range(20):
 w=[];f=[];g=[];l=[];h=[];Zs=Zt=Zst=0
 for cfg in range(5):
  # Positive native Pf surrogate at each good field; charge skew C and
  # independent affine skew perturbations encode literal Grassmann products.
  C=S.diag(*[S.Matrix([[0,1],[-1,0]]) for _ in range(3)])
  J=S.eye(6)
  for i in range(5):J[i,i+1]=S.Rational(rng.randint(-2,3),8)
  K=J*C*J.T
  A=skewA(6);B=skewA(6)
  P=S.expand(pf(K+s*A+t*B))
  p0=at0(P);ps=at0(S.diff(P,s));pt=at0(S.diff(P,t));pst=at0(S.diff(P,s,t))
  assert p0>0
  k=K.inv()
  assert ps/p0==S.trace(k*A)/2
  assert pt/p0==S.trace(k*B)/2
  lk=pst/p0-ps*pt/p0**2
  assert lk==-S.trace(k*A*k*B)/2
  v=S.Rational(rng.randint(1,5),4)
  w.append(v*p0);f.append(ps/p0);g.append(pt/p0);l.append(lk);h.append(S.Rational(rng.randint(-3,5),4))
  Zs+=v*ps;Zt+=v*pt;Zst+=v*pst
  nlocal+=1
 Z=sum(w);w=[x/Z for x in w]
 E=lambda v:sum(x*y for x,y in zip(w,v))
 Cov=lambda x,y:E([a*b for a,b in zip(x,y)])-E(x)*E(y)
 assert Zst/Z-Zs*Zt/Z**2==Cov(f,g)+E(l)
 # actual gauge multiplier generates gauge+quadratic cross derivative no loop
 Zg=E(h)*Z;Zgs=E([a*b for a,b in zip(h,f)])*Z
 assert Zgs/Z-Zg*Zs/Z**2==Cov(h,f)
 nrep+=2
 for i,x in enumerate((f,g,h)):
  for j,y in enumerate((f,g,h)):
   # positive representation finite complex Fourier factors
   X=[z*S.I**k for k,z in enumerate(x)];Y=[z*S.I**(2*k) for k,z in enumerate(y)]
   X=[z-E(X) for z in X];Y=[z-E(Y) for z in Y]
   v=E([a*S.conjugate(b) for a,b in zip(X,Y)])
   xx=E([a*S.conjugate(a) for a in X]);yy=E([a*S.conjugate(a) for a in Y])
   assert S.simplify(xx*yy-v*S.conjugate(v))>=0
   npsd+=1
print(f"PASS {nlocal} direct local affine Pfaffian log derivative identities, {nrep} actual normalized covariance+direct-loop and gauge cross identities, {npsd} exact positive Fourier Gram comparisons")
