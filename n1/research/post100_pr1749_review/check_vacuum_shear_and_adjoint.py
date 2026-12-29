import sympy as S
from random import Random
rng=Random(1749);I=S.I
def up(z):return S.Matrix([[1,z],[0,1]])
def lo(z):return S.Matrix([[1,0],[z,1]])
D=S.diag(2,S.Rational(1,2))
checks=0
for i in range(100):
 z=S.Rational(rng.randrange(-9,10),3)+I*S.Rational(rng.randrange(-9,10),7)
 w=S.Rational(rng.randrange(-9,10),5)+I*S.Rational(rng.randrange(-9,10),11)
 assert up(z+w)==up(z)*up(w)
 assert lo(z+w)==lo(z)*lo(w)
 assert D*up(z)==up(4*z)*D
 assert lo(z)*D==D*lo(4*z)
 A=up(z)*lo(w)*up(z-w)*D
 assert S.expand(A.det())==1
 if A[1,0]!=0:
  assert (A-up((A[0,0]-1)/A[1,0])*lo(A[1,0])*up((A[1,1]-1)/A[1,0])).applyfunc(S.simplify)==S.zeros(2)
 else:assert (lo(1)*A)[1,0]!=0
 checks+=6
def mat():return S.Matrix(2,2,[rng.randrange(-2,3)+I*rng.randrange(-2,3) for _ in range(4)])
for i in range(70):
 Q=S.BlockMatrix([[S.zeros(2),mat()],[mat(),S.zeros(2)]]).as_explicit(); Qb=-Q.H
 for p in (0,1):
  X=S.diag(mat(),mat()) if p==0 else S.BlockMatrix([[S.zeros(2),mat()],[mat(),S.zeros(2)]]).as_explicit()
  s=(-1)**p
  Y=X.H
  dq=Q*X-s*X*Q; db=Qb*Y-s*Y*Qb
  assert (dq.H-s*db).applyfunc(S.expand)==S.zeros(4)
  checks+=1
 v=S.Matrix([rng.randrange(-2,3)+I*rng.randrange(-2,3) for _ in range(4)])
 assert S.expand((v.H*(Q*Qb+Qb*Q)*v)[0])==-S.expand(((Q*v).H*(Q*v)+(Qb*v).H*(Qb*v))[0])
 checks+=1
print(f'PASS: {checks} exact rational complex shear/factorization and graded-adjoint/vacuum norm identities')
