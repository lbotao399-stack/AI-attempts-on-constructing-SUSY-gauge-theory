"""Finite exact native proof covariance collapse; not physical guard smallness."""
import sympy as S
from itertools import product,combinations
def psd(X):
 assert X==X.T
 return all(X.extract(i,i).det()>=0 for k in range(1,X.rows+1) for i in combinations(range(X.rows),k))
n=0
for x,y,k in product(range(-1,2),range(-1,2),[S.Rational(1,3),S.Rational(1,2),S.Rational(2,3)]):
 F=S.diag(S.Rational(1,4),S.Rational(1,3),S.Rational(1,2))
 A=S.eye(3); t=S.Integer(1); M=(S.eye(3)+t*A*F.inv()*A.T).inv()
 steps=[(S.Matrix([[S.Rational(1,2),S.Rational(x,5),0],[0,S.Rational(y,5),S.Rational(1,3)]]),S.Matrix([[1,x,0],[x,x*x,0],[0,0,0]])),(S.Matrix([[S.Rational(1,3),S.Rational(y,5)]]),S.Matrix([[1,y],[y,y*y]]))]
 for T,W in steps:
  I=S.eye(M.rows); Io=S.eye(T.rows)
  assert psd(I-T.T*T) and psd(W)
  E=T*(I-M); B=Io+k*T*(I-M)*T.T
  Mn=(B+k*E*(M+W).inv()*E.T).inv()
  C=W*(I+W).inv()
  F+=t*A.T*C*A; t*=k; A=T*A
  Gn=F+t*A.T*A
  Mc=Io-t*A*Gn.inv()*A.T
  assert Mn==Mc
  assert psd(Mc) and psd(Io-Mc)
  assert psd(F-t*A.T*Mc*A)
  M=Mn;n+=1
print(f'PASS: {n} exact noncommuting two-stage native precision collapse and positive contraction identities.')
