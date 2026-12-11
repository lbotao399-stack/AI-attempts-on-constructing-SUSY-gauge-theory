"""Independent native D06 R142 author recheck of referee order-one static insertion, not Wilson data."""
from fractions import Fraction as F
from itertools import product
from sympy import Matrix, I, eye, Rational, diag, zeros, expand_complex
ct=0
for n in (3,4):
  for p in range(1,n):
    P=diag(*[1 if i<p else 0 for i in range(n)]);Q=eye(n)-P
    H=diag(*list(range(1,n+1)))
    B=Matrix(n,n,lambda i,j:(2*i+3*j+7)%5-2+I*(i+2*j-3))
    B=(B+B.H)/20
    for x,z in product((Rational(1,17),I/23),(2+3*I,-1+3*I,Rational(1,11))):
      K=H+x*B
      f=(K+z*eye(n)).inv();s=(K+z*P).inv()
      assert (f-s+z*s*Q*s-z*z*s*Q*f*Q*s).applyfunc(expand_complex)==zeros(n)
      lo=list(range(p)); hi=list(range(p,n)); C=K.extract(hi,hi).inv()
      Bc=K.extract(lo,hi); Dp=K.extract(hi,lo)
      L=(K.extract(lo,lo)-Bc*C*Dp+z*eye(p)).inv()
      v=Matrix([i+1+(2*i-1)*I for i in range(n)]); vl=Matrix([[2-i+I*i for i in range(n)]])
      vh=v.extract(hi,[0]); vhl=vl.extract([0],hi)
      u=v.extract(lo,[0])-Bc*C*vh; ul=vl.extract([0],lo)-vhl*C*Dp
      got=-vl*s*Q*s*v
      pred=-vhl*C*C*vh+vhl*C*C*Dp*L*u+ul*L*Bc*C*C*vh-ul*L*Bc*C*C*Dp*L*u
      assert (got-pred).applyfunc(expand_complex)==zeros(1)
      ct+=1
for eps,eta in product((F(1,10000),F(1,10),F(1,1)),(F(1,1000),F(1,2))):
  assert 2-2*(1+eps)==-2*eps < 0
  assert 8+F(15,16)-2*(6+F(15,32)+2*eta+eps)==-4-4*eta-2*eps < 0
  assert (6+F(15,32)+2*eta+eps)-(6+F(15,32)+2*eta)>0
print(f'PASS {ct} exact noncommuting full matrix retardation identities plus 30 full four-term Schur-correction checks (complex spatial and spectral parameters), 18 genuine exponent/margin guards.')
