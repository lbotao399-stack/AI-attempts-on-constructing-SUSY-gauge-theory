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
Qp=s.Rational(3,5)*s.eye(2); Qp=Qp.row_join(s.Rational(4,5)*s.eye(2))
Qm=s.Rational(5,13)*s.eye(2); Qm=Qm.row_join(s.Rational(12,13)*s.eye(2))
Q=s.diag(Qp,Qm)
assert Q*Q.T==s.eye(4)
def T(S,dim):
 A=S[:dim,:dim]; B=S[dim:,dim:]; X=S[:dim,dim:]
 return s.simplify(s.trace(A)*s.trace(B)/4+s.trace(X*X.H)/2)
checks=0
for D in Ds:
 for t in [s.Rational(1,3),s.Rational(1,7),s.Integer(1)]:
  Dt=t*s.eye(8)+(1-t)*D
  S=(Dt.inv()-s.eye(8)).applyfunc(s.simplify)
  a=T(S,4); b=T(Q*S*Q.T,2)
  assert a>=b and b>=0
  # deterministic row maps with H: exact finite trace identity
  Hmat=s.BlockMatrix([[s.zeros(2),H],[-H.H,s.zeros(2)]]).as_explicit()
  rec=M*S*M.H+Hmat
  full=s.simplify(-pf(rec*Cf))
  assert s.simplify(full-T(rec,2))==0
  # single quaternion row norms are exact sum of squared block norms
  Mp=s.simplify((U*U.H)[0,0]); Mm=s.simplify((V*V.H)[0,0])
  rhs=s.sqrt(Mp*Mm*a)+s.sqrt(n2(H))
  assert float(s.N(s.sqrt(full)-rhs,40))<1e-25
  checks+=1
print('PASS',checks,'exact susceptibility compression and reconstruction identities, numerical norm comparison')
