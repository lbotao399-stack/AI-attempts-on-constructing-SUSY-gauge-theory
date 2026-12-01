"""Exact rational checks for the flat Nambu and color-charge formulas."""
import sympy as s
from itertools import product
I=s.I
eye=s.eye(2)
z=s.zeros(2)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
eps=s.Matrix([[0,1],[-1,0]])
checks=0
for b in (s.Rational(3,2),s.Rational(5,3),s.Rational(11,3)):
 for v in product((s.Rational(0),s.Rational(1,2),s.Rational(-2,3)), repeat=3):
  P=sum((-a*eps*q for a,q in zip(v,pauli)),z)
  d=sum(a*a for a in v)
  assert (P.H*P).applyfunc(s.simplify)==d*eye
  S=((b+d/b)*eye).row_join(P.H/b).col_join((P/b).row_join(eye/b))
  E=(b+(1+d)/b)/2
  D=(b+(d-1)/b)/2
  assert ((S-E*s.eye(4))**2).applyfunc(s.simplify)==((D*D+d/b**2)*s.eye(4))
  J=s.diag(1,1,-1,-1)
  for N in (1,2,3):
   G=(s.eye(4)+S**N).inv().applyfunc(s.simplify)
   g=G[:2,:2]
   assert g==g[0,0]*eye
   assert (s.eye(4)+J*(S**N)*J)*J*G*J==s.eye(4) or ((s.eye(4)+J*(S**N)*J)*J*G*J).applyfunc(s.simplify)==s.eye(4)
   assert (G+J*G*J)[:2,2:]==z
   checks+=3
  checks+=2
# Explicit trace of C2 on two spin triplets with independent local occupations.
def ann(i,k):
 if not k&(1<<i): return None
 return k^(1<<i), (-1)**((k&((1<<i)-1)).bit_count())
def cre(i,k):
 if k&(1<<i): return None
 return k|(1<<i), (-1)**((k&((1<<i)-1)).bit_count())
def eps3(j,a,b):
 if len({j,a,b})<3:return 0
 return (-1)**sum(x>y for i,x in enumerate((j,a,b)) for y in (j,a,b)[i+1:])
def c2_diag(k):
 total=0
 for j in range(3):
  out={}
  for spin,a,b in product(range(2),range(3),range(3)):
   e=eps3(j,a,b)
   q=ann(3*spin+b,k)
   if not e or q is None:continue
   r=cre(3*spin+a,q[0])
   if r is not None:out[r[0]]=out.get(r[0],0)+e*q[1]*r[1]
  total+=sum(v*v for v in out.values())
 return total
for n in (s.Rational(0),s.Rational(1,9),s.Rational(2,5),s.Rational(3,5),s.Rational(1)):
 val=sum(n**k.bit_count()*(1-n)**(6-k.bit_count())*c2_diag(k) for k in range(64))
 assert val==12*n*(1-n)
 checks+=1
assert (1-s.sqrt(s.Rational(1444,1453)))/2>0
print(f"{checks+1} exact flat Nambu, inversion, and charge checks passed")
