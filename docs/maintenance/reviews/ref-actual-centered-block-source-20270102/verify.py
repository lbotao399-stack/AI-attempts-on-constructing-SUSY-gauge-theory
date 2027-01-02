import itertools as it
import numpy as np
import sympy as s
from functools import lru_cache

checks=0
for N in range(1,17):
  n=3*N
  for x in range(N):
    c=3*x+1
    for cut in range(n):
      e=lambda z:-1 if z%n==cut else 1
      assert 1+e(c)+e(c-1) in (1,3)
      checks+=1
# actual one-cell signed path in four physical directions
rng=np.random.default_rng(721)
for nn in [3,6]:
  # just one cell at center 1 along each axis; random actual SO(3) mid links
  center=(1,)*4
  ys=list(it.product(range(3),repeat=4))
  cut=tuple(int(v) for v in rng.integers(0,nn,size=4))
  U={}
  for z in ys:
    for i in range(4):
      q,_=np.linalg.qr(rng.normal(size=(3,3)))
      q[:,0]*=np.linalg.det(q)
      U[z,i]=q
  psi={y:rng.normal(size=3)+1j*rng.normal(size=3) for y in ys}
  def sign(z,i):return -1 if z[i]==cut[i] else 1
  ds=0.
  for z in ys:
    for i in range(4):
      if z[i]==2: continue
      yy=list(z);yy[i]+=1;yy=tuple(yy)
      ds+=np.linalg.norm(sign(z,i)*U[z,i]@psi[yy]-psi[z])**2
  Br=0;es=0;bb=0
  for y in ys:
    x=list(center);T=np.eye(3);e=1
    for i in range(4):
      if y[i]==x[i]: continue
      if y[i]>x[i]:
        T=T@U[tuple(x),i];e*=sign(tuple(x),i);x[i]+=1
      else:
        x[i]-=1;T=T@U[tuple(x),i].T;e*=sign(tuple(x),i)
    assert tuple(x)==y
    assert np.linalg.norm(e*T@psi[y]-psi[center])**2<=4*ds+1e-9
    Br=Br+T@psi[y]/9;bb=bb+T@T.T/81;es+=e
  assert np.linalg.norm(bb-np.eye(3))<1e-10 and es in [1,3,9,27,81]
  assert sum(np.linalg.norm(v)**2 for v in psi.values())<=1e7*(np.linalg.norm(Br)**2+ds)

J=s.Matrix([[0,1],[-1,0]])
Cf=s.diag(J,J);Cc=J
B=(s.eye(2)*s.Rational(3,5)).row_join(s.eye(2)*s.Rational(4,5))
assert B*B.T==s.eye(2) and B*Cf==Cc*B
def pf(A):
  @lru_cache(None)
  def f(ids):
    if not ids:return s.Integer(1)
    return s.expand(sum((-1)**(j+1)*A[ids[0],ids[j]]*f(ids[1:j]+ids[j+1:])
                        for j in range(1,len(ids))))
  return f(tuple(range(A.rows)))
for a,b in it.product([0,s.Rational(1,3),1],repeat=2):
  if a==0 and b==0: continue
  D=s.diag(a,a,b,b); A=D+B.T*B
  assert A.det()!=0
  L=A.inv()*B.T
  De=s.eye(2)-B*L
  K=(Cf*A).row_join(-B.T*Cc).col_join((-Cc*B).row_join(Cc))
  S=s.eye(4).row_join(L).col_join(s.zeros(2,4).row_join(s.eye(2)))
  assert S.det()==1 and S.T*K*S==s.diag(Cf*A,Cc*De)
  assert pf(K)/pf(Cc)==pf(Cf*D)
  assert pf(K)==pf(Cf*A)*pf(Cc*De)
  # all ordered source coefficients via arbitrary skew probe on fine modes;
  # source transforms with the same triangular shift, including singular D/De.
  for p,q in it.combinations(range(4),2):
    Jp=s.zeros(6);Jp[p,q]=s.Rational(1,7);Jp[q,p]=-s.Rational(1,7)
    assert pf(K+Jp)==pf(S.T*(K+Jp)*S)
    assert pf(K+Jp)/pf(Cc)==pf(Cf*D+Jp[:4,:4])
    checks+=1
  # physical noise (-C), auxiliary (+C) and local shift (-2C) exact pair.
  assert (-J)[0,1]==J[0,1]+(-2*J)[0,1]
print(f"PASS {checks} exact seam and Gaussian checks, 2 finite random centered-cell Poincare audits")
