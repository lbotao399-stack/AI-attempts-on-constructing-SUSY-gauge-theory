import sympy as s
import random
rng=random.Random(1639)
J=s.Matrix([[0,1],[-1,0]])
checks=0
def clean(X): return X.applyfunc(s.expand)
# Factor out l0² before computing polynomial coefficients, avoiding
# unnecessary simplification of the same sqrt(L) factors.
def add(X,Y):
 return {k:clean(X.get(k,s.zeros(2))+Y.get(k,s.zeros(2))) for k in X.keys()|Y.keys()}
def mul(X,Y):
 out={}
 for (p,q),a in X.items():
  for (r,t),b in Y.items():
   k=p+r,q+t;out[k]=clean(out.get(k,s.zeros(2))+a*b)
 return out
for L in [3,5,7,9,11]:
 l0=s.sqrt(L)/L**2;l1=s.sqrt(L)/L**3
 I=s.eye(2)
 for _ in range(16):
  K=rng.randint(-5,5)*J
  M=s.Matrix(2,2,lambda i,j:rng.randint(-4,4)+s.I*rng.randint(-3,3))
  R=s.Matrix(2,2,lambda i,j:rng.randint(-3,3)+s.I*rng.randint(-4,4))
  ApT={(0,0):I,(1,0):R.T}; Aq={(0,0):I,(0,1):R}
  BpT={(1,0):s.I*I/L}; Bq={(0,1):s.I*I/L}
  C=lambda X,Y,Z:mul(mul(X,{(0,0):Y}),Z)
  F=add(add(C(ApT,K,Aq),C(BpT,M,Aq)),C(ApT,-M.T,Bq))
  assert all(clean(v+F.get((b,a),s.zeros(2)).T)==s.zeros(2) for (a,b),v in F.items())
  assert F[0,0]==K
  d=clean(F[1,0]/s.I); T=clean(R.T*K/s.I)
  assert clean(d-M/L-T)==s.zeros(2)
  assert clean(F[0,1]/s.I+d.T)==s.zeros(2)
  assert clean(L*(d-T))==M
  checks+=5
 assert s.simplify(l0*l0-L**-s.Integer(3))==0
 assert s.simplify(l0*l1-L**-s.Integer(4))==0
 assert s.simplify((L**4*l1)**2-L**3)==0
print('PASS',checks,'exact same-side triangular flat jet identities, retaining arbitrary source off-diagonal')
# Parity-source check: actual projected first derivative vanishes even
# with arbitrary opposite-half blocks, not necessarily A'_b=0.
Gamma=s.diag(1,1,-1,-1)
pc=0
for P in [s.diag(1,1,0,0),s.diag(0,0,1,1)]:
 for _ in range(32):
  X=s.Matrix(2,2,lambda i,j:rng.randint(-9,9)+s.I*rng.randint(-4,4))
  Y=s.Matrix(2,2,lambda i,j:rng.randint(-9,9)+s.I*rng.randint(-4,4))
  D=s.BlockMatrix([[s.zeros(2),X],[Y,s.zeros(2)]]).as_explicit()
  assert Gamma*D*Gamma==-D
  assert P*D*P==s.zeros(4)
  K=P*s.diag(J,J)*P
  assert P*D.T*K*P==s.zeros(4)
  pc+=1
print('PASS',pc,'exact projected off-diagonal parity checks')
