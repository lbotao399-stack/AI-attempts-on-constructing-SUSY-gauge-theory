"""Exact order/color check of actual A H^-1 B structure, not a numerical physical lattice sample."""
import sympy as s
from itertools import product
J=[s.Matrix(3,3,lambda a,b:-2*s.LeviCivita(a,c,b)) for c in range(3)]
I=s.eye(3); U=s.eye(2)
B=[s.diag(1,0),s.diag(0,1)]; A=[s.diag(1,0),s.diag(0,1)]
# Derivatives of complementary projectors, and arbitrary actual-shaped fine-only ticket pair jets.
Af=[s.Matrix([[0,2],[3,0]]),s.Matrix([[0,-2],[-3,0]])]
Bc=[s.Matrix([[0,5],[7,0]]),s.Matrix([[0,-5],[-7,0]])]
T=[s.Matrix([[2,3],[1,4]]),s.Matrix([[5,2],[1,7]])]
Tf=[s.Matrix([[1,2],[3,4]]),s.Matrix([[3,1],[2,7]])]
C=[T[v]*A[v] for v in (0,1)]
Cf=[Tf[v]*A[v]+T[v]*Af[v] for v in (0,1)]
zero=s.zeros(2)
H=sum((B[v]*C[v] for v in (0,1)),zero)
Hf=sum((B[v]*Cf[v] for v in (0,1)),zero)
Hc=sum((Bc[v]*C[v] for v in (0,1)),zero)
Hcf=sum((Bc[v]*Cf[v] for v in (0,1)),zero)
X=H.inv()
# Independent ring multiplication of coefficient arrays 1,f,c,fc in dual commuting parameters.
def k(A,B):return s.kronecker_product(A,B)
def add(a,b):return [x+y for x,y in zip(a,b)]
def mul(a,b):
    return [a[0]*b[0], a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],
            a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0]]
def inv(a):
    # solve a*y=1 coefficient by coefficient rather than assume mixed formula
    z=s.zeros(a[0].rows); y=[a[0].inv(),z,z,z]
    for i in (1,2,3):y[i]=-y[0]*mul(a,y)[i]
    assert mul(a,y)==[s.eye(a[0].rows),z,z,z]
    return y
Z=s.zeros(6)
for u,d in product(range(2),range(3)):
  got=s.zeros(2,6)
  for a in range(3):
    AA=[[k(A[v],I),k(Af[v],J[a]),Z,Z] for v in range(2)]
    BB=[[k(B[v],I),Z,k(Bc[v],J[d]),Z] for v in range(2)]
    TT=[[k(T[v],I),k(Tf[v],J[a]),Z,Z] for v in range(2)]
    HH=add(mul(BB[0],mul(TT[0],AA[0])),mul(BB[1],mul(TT[1],AA[1])))
    mixed=mul(mul(AA[u],inv(HH)),BB[u])[3]
    for p,q in product(range(2),range(6)):got[p,q]+=mixed[3*p+a,q]
  expected=8*A[u]*X*(Hc*X*Hf-Hcf)*X*B[u]
  assert got==s.Matrix(2,6,lambda p,q: expected[p,q//3]*int(q%3==d))
  print('u,d',u,d,'surviving block',list(expected))
for v in range(2):assert B[v]*(C[v]*X*Hf-Cf[v])==zero
print('six exact full mixed coefficient arrays agree; complementary-row identity passes')
