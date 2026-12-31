"""Exact finite signed channels, cut/resolvent and trace signs; not a physical lattice simulation."""
from random import Random
from fractions import Fraction as Q
from sympy import Matrix,eye,zeros
from itertools import product
rng=Random(273143)
checks=0
for n in range(2,6):
 for _ in range(30):
  def mat(r,c):return Matrix([[Q(rng.randrange(-5,6),7) for j in range(c)]for i in range(r)])
  P=mat(n+2,n); D=mat(n+2,n);R=P+D
  # Two dummy trunk coordinates have exact sleepy identity and zero physical row.
  Pfull=P.row_join(zeros(n+2,2)); Rfull=R.row_join(zeros(n+2,2)); E=Rfull-Pfull
  sleepy=eye(n+2); sleepy[:n,:n]=zeros(n,n)
  A=Rfull.T*Rfull+sleepy; B=Pfull.T*Pfull+sleepy
  assert A-B==E.T*Rfull+Pfull.T*E
  if A.det() and B.det():
   X=A.inv();Y=B.inv();assert X-Y==-X*(A-B)*Y
   L=mat(3,n).row_join(zeros(3,2));assert L*Y*L.T==L[:,:n]*B[:n,:n].inv()*L[:,:n].T
  # Orthogonal signed permutations preserve the physical pin square, independent of sign count.
  v=mat(n,1); acc=Q(0)
  for s in range(5):
   perm=list(range(n));rng.shuffle(perm); J=zeros(n,n)
   for i,j in enumerate(perm):J[i,j]=rng.choice([-1,1])
   acc+=(v.T*J.T*J*v)[0]
  assert acc/5==(v.T*v)[0]
  checks+=1
traces=0
for g,a,b,c,d in product(range(-2,3),repeat=5):
 assert g*(c*b-d*a)-g*(a*d-b*c)==-2*(a*g*d-b*g*c)
 traces+=1
print(f'PASS {checks} signed Gram/cut/resolvent dummy-coordinate controls, {traces} exact skew trace pairs')
