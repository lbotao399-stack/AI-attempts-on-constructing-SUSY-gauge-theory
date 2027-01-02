import sympy as s
import itertools
from functools import lru_cache
J=s.Matrix([[0,1],[-1,0]])
G=s.diag(1,1,1,1,-1,-1,-1,-1); C=s.diag(J,J,-J,-J); R=s.diag(J,J,J,J)
def pf(M):
 @lru_cache(None)
 def f(ii):
  if not ii:return s.Integer(1)
  return s.expand(sum((-1)**(j+1)*M[ii[0],ii[j]]*f(ii[1:j]+ii[j+1:]) for j in range(1,len(ii))))
 return f(tuple(range(M.rows)))
def quat(a,b): return s.Matrix([[a,b],[-s.conjugate(b),s.conjugate(a)]])
def n2(X):return s.expand(X.det())
X=s.BlockMatrix([[quat(1,2),quat(s.I,1)],[quat(2,1+s.I),quat(0,2-s.I)]]).as_explicit()/7
K=s.BlockMatrix([[s.zeros(4),X],[-X.H,s.zeros(4)]]).as_explicit()
Ds=[(s.eye(8)+K*k).inv() for k in range(-2,3)]
Ds.extend([s.diag(0,0,1,1,0,0,1,1),s.diag(0,0,0,0,1,1,1,1),s.diag(1,1,0,0,1,1,1,1)])
U=quat(1,s.I).row_join(quat(2,-s.I))/9
V=quat(0,2).row_join(quat(s.I,1))/5
H=quat(1+s.I,2)/11
M= s.diag(U,V)
Cf=s.diag(J,-J)
Hsk=s.BlockMatrix([[s.zeros(2),H*(-J)],[-(H*(-J)).T,s.zeros(2)]]).as_explicit()
checks=0
# Undivided Gaussian source via auxiliary skew block with source pairs:
# Pf block [ CD, M^T; -M, -M C M^T + Hsk ] produces ordered all-four centered source.
# Direct use adjugate polynomial through symbolic t at selected singular tests.
for D in Ds:
 assert all(v.applyfunc(s.simplify)==s.zeros(8) for v in [D.T*C-C*D,D.H-G*D*G,D+D.H-2*D.H*D])
 for t in [s.Rational(1,3),s.Rational(1,7),s.Integer(1)]:
  Dt=t*s.eye(8)+(1-t)*D
  p=s.simplify(pf(C*Dt)/pf(C))
  S=Dt.inv()-s.eye(8)
  A=S[:4,:4]; B=S[4:,4:]; XX=S[:4,4:]
  a=s.simplify((U*A*U.H)[0,0]); b=s.simplify((V*B*V.H)[0,0])
  Y=U*XX*V.H
  assert a>=0 and b>=0 and p>0
  full=s.simplify(-p*pf(M*S*C*M.T+Hsk))
  assert s.simplify(full-p*(a*b+n2(Y+H)))==0
  vals=[]
  for j,k in itertools.product(range(2),repeat=2):
   aj=s.simplify(A[2*j,2*j]); bk=s.simplify(B[2*k,2*k]); x=XX[2*j:2*j+2,2*k:2*k+2]
   c=s.simplify(p*(aj*bk+n2(x)))
   assert c>=0
   vals.append(s.sqrt(n2(U[:,2*j:2*j+2]))*s.sqrt(n2(V[:,2*k:2*k+2]))*s.sqrt(c))
  rhs=sum(vals)+s.sqrt(p*n2(H))
  assert float(s.N(s.sqrt(full)-rhs,40))<1e-25
  checks+=1
# Singular index-zero: diagonal product survives with X=0.
t=s.symbols('t',positive=True)
D=Ds[5]; Dt=t*s.eye(8)+(1-t)*D; p=pf(C*Dt)/pf(C); S=Dt.inv()-s.eye(8)
lim=s.limit(-p*pf(M*S*C*M.T+Hsk),t,0)
assert lim==s.simplify(n2(U[:,:2])*n2(V[:,:2])) and lim>0
print('PASS',checks,'exact positive centered-pair identities, numerical Minkowski comparisons, and exact singular index-zero limit')
