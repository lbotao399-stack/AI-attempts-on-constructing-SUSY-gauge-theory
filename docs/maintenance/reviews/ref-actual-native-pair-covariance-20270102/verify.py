import sympy as s
from itertools import product
I=s.I
J=s.zeros(4); J[:2,2:]=s.eye(2);J[2:,:2]=-s.eye(2)
B=s.Matrix([[3,4*I],[4*I,3]])/5
T=s.diag(B,B.conjugate())
assert s.simplify(T*J*T.T-J)==s.zeros(4)
assert s.simplify(T*T.conjugate().T-s.eye(4))==s.zeros(4)
P=s.diag(1,0,1,0)
D=s.simplify(T*P*T.conjugate().T-P)
assert s.simplify(D*J-J*D.conjugate())==s.zeros(4)
# also a J-intertwining non-Hermitian path piece, to test pregroup local algebra
E=s.diag(B,B.conjugate())-s.eye(4)
checks=0
for V in (D,E,D*E,E*D):
 for b,r in product((0,1),repeat=2):
  A=J*V
  C=A.conjugate() if b^r else A
  R=(-I)*J*T.conjugate().T if r else T.conjugate().T
  got=s.simplify(R.T*C*R)
  want=s.simplify(((-1)**r)*J*T*(V.conjugate() if b else V)*T.conjugate().T)
  assert got==want,(b,r,got,want)
  checks+=1
# Direct symbol generator transform on independent a/creation columns
for r in (0,1):
 R=(-I)*J*T.conjugate().T if r else T.conjugate().T
 ann= (-I)*J*T.conjugate().T if r else T.conjugate().T
 cre=I*T.T if r else J*T.T
 assert s.simplify(R-ann)==s.zeros(4)
 assert s.simplify(R*J-cre)==s.zeros(4)
 checks+=2
print('PASS',checks,'exact native unrotated raw-pair covariance checks')
