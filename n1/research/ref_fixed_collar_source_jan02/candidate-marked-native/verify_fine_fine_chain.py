import sympy as s
from itertools import product
G=[s.Matrix(3,3,lambda a,b:-2*s.LeviCivita(a,c,b)) for c in range(3)]
I=s.eye(3); Z=s.zeros(6); zero=s.zeros(2)
def k(A,B):return s.kronecker_product(A,B)
A=[s.diag(1,0),s.diag(0,1)];B=A
Af=[s.Matrix([[0,2],[3,0]]),s.Matrix([[0,-2],[-3,0]])]
Ag=[s.Matrix([[0,5],[7,0]]),s.Matrix([[0,-5],[-7,0]])]
Ada=[s.Matrix([[2,3],[5,7]]),s.Matrix([[-2,-3],[-5,-7]])]
Aad=[s.Matrix([[1,4],[6,8]]),s.Matrix([[-1,-4],[-6,-8]])]
T=[s.Matrix([[2,3],[1,4]]),s.Matrix([[5,2],[1,7]])]
Tf=[s.Matrix([[1,2],[3,4]]),s.Matrix([[3,1],[2,7]])]
Tg=[s.Matrix([[8,5],[1,7]]),s.Matrix([[3,8],[2,9]])]
Tda=[s.Matrix([[4,7],[6,9]]),s.Matrix([[9,4],[2,5]])]
Tad=[s.Matrix([[3,8],[4,5]]),s.Matrix([[6,1],[5,2]])]
C=[T[v]*A[v] for v in (0,1)]
Cf=[Tf[v]*A[v]+T[v]*Af[v] for v in (0,1)]
Cg=[Tg[v]*A[v]+T[v]*Ag[v] for v in (0,1)]
Cda=[Tda[v]*A[v]+Tg[v]*Af[v]+T[v]*Ada[v] for v in (0,1)]
H=sum((B[v]*C[v] for v in (0,1)),zero);Hf=sum((B[v]*Cf[v] for v in (0,1)),zero);Hg=sum((B[v]*Cg[v] for v in (0,1)),zero);Hda=sum((B[v]*Cda[v] for v in (0,1)),zero);X=H.inv()
def add(a,b):return [x+y for x,y in zip(a,b)]
def mul(a,b):return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0]]
def inv(a):
  y=[a[0].inv(),Z,Z,Z]
  for i in (1,2,3): y[i]=-y[0]*mul(a,y)[i]
  return y
for u,d in product(range(2),range(3)):
  got=s.zeros(2,6)
  for a in range(3):
    AA=[[k(A[v],I),k(Af[v],G[a]),k(Ag[v],G[d]),k(Aad[v],G[a]*G[d])+k(Ada[v],G[d]*G[a])] for v in range(2)]
    BB=[[k(B[v],I),Z,Z,Z] for v in range(2)]
    TT=[[k(T[v],I),k(Tf[v],G[a]),k(Tg[v],G[d]),k(Tad[v],G[a]*G[d])+k(Tda[v],G[d]*G[a])] for v in range(2)]
    HH=add(mul(BB[0],mul(TT[0],AA[0])),mul(BB[1],mul(TT[1],AA[1])))
    mixed=mul(mul(AA[u],inv(HH)),BB[u])[3]
    for p,q in product(range(2),range(6)):got[p,q]+=mixed[3*p+a,q]
  expected=8*(Ada[u]*X*B[u]-Ag[u]*X*Hf*X*B[u]+A[u]*X*Hg*X*Hf*X*B[u]-A[u]*X*Hda*X*B[u])
  assert got==s.Matrix(2,6,lambda p,q: expected[p,q//3]*int(q%3==d))
print('six exact full fine/fine mixed coefficient arrays agree')
