from itertools import combinations,product
import sympy as s
with open('verify_real_mass_log_ode.py') as f:
 code=f.read().split('for ca,sa in')[0]
exec(code)
for ca,sa in [(s.Integer(1),s.Integer(0)),(s.Rational(3,5),s.Rational(4,5))]:
 U=s.BlockMatrix([[ca*s.eye(2),sa*s.eye(2)],[-sa*s.eye(2),ca*s.eye(2)]]).as_explicit()
 P=U*s.diag(0,0,1,1)*U.T
 t=[sum((P[j,i]*a[j] for j in range(d)),Z) for i in range(d)]
 t += [sum(((s.eye(d)-P)[j,i]*c[j] for j in range(d)),Z) for i in range(d)]
 E=s.Matrix.hstack(s.eye(d),J); B=s.Matrix.hstack(J*P.T,s.eye(d)-P)
 kappa=B*E.T
 assert kappa==(2*P-s.eye(d))*J
 p=s.zeros(D,1)
 for i,j in combinations(range(d),2):
  p[(1<<i)|(1<<j),0]=s.Matrix([[U[i,2],U[i,3]],[U[j,2],U[j,3]]]).det()
 for case in range(3):
  M=s.zeros(d)
  for i in range(d):
   for j in range(i):
    M[i,j]=s.Rational(((i+2)*(j+5)+case)%7-3,23);M[j,i]=-M[i,j]
  ZZ=-M*(s.eye(d)+kappa*M).inv()
  assert ZZ.T==-ZZ
  Y=E.T*ZZ*E
  fac=s.sqrt((s.eye(d)+M*kappa).det())
  assert fac.is_positive
  direct=exp_nil(Qmat(-M,raw))*p
  ordered=fac*exp_nil(Qmat(Y,t))*p
  assert direct==ordered
print('six exact arbitrary skew sources: full rotated occupied state and scalar log PASS')
