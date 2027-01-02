"""Exact algebra check of actual auxiliary SD and same-chiral finite row."""
from verify_mixed_auxiliary_contacts import *
from fractions import Fraction as F
import sympy as sy
from itertools import combinations
random.seed(934)
nsd=0
for n in [4,8]:
 C=[[-kap(i,j) for j in range(n)] for i in range(n)]
 for trial in range(7):
  M=[[0]*n for _ in range(n)]; Q={}
  for i in range(n):
   for j in range(i+1,n):
    M[i][j]=0 if trial==0 else random.randrange(-2,3);M[j][i]=-M[i][j]
    Q=add(Q,word((i,j)),M[i][j])
  D=[[-sum(C[i][k]*M[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
  G={0:1};P={0:1}
  for k in range(1,n//2+1):
   P=smul(mul(P,Q),F(1,k));G=add(G,P)
  top=(1<<n)-1
  def fiber(A):return mul(G,W(A)).get(top,0)
  for i in range(n):
   slope={}
   for p in range(n):slope=add(slope,gen(p),M[p][i])
   for mask in range(1<<n):
    S={mask:1};T=mul(S,slope)
    for j in range(n):T=add(T,deriv(S,j),(1 if i==j else 0)-D[j][i])
    assert fiber(T)==0
    nsd+=1
print("PASS",nsd,"exact auxiliary SD relations, including singular arbitrary skew samples")
I=sy.I
g=[sy.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),sy.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),sy.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),sy.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=sy.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
eps=lambda a,b,c:sy.LeviCivita(a,b,c)
nt=0
for r,s in combinations(range(4),2):
 Fp=[2,-3,4]
 Fij={(i,j):[i+2*j+1,2*i-j,-i-j+2] for i,j in combinations(range(4),2)}
 for i,j in list(Fij):Fij[(j,i)]=[-v for v in Fij[(i,j)]]
 for i in range(4):Fij[(i,i)]=[0,0,0]
 for alpha,b in product(range(4),repeat=2):
  if alpha//2==b//2:continue
  a0=7
  gauge=sum((a0*(1 if a==c else 0)*((g[r]-g[s])[alpha,t])+sum(eps(a,c,d)*Fp[d] for d in range(3))*(g[r]+g[s])[alpha,t])*C[b,t]*int(a==c) for a,c,t in product(range(3),range(3),range(4)))
  shift=sum(Fp[a]*Fij[i,j][a]*(g[i]*g[j]*C)[alpha,b] for i,j,a in product(range(4),range(4),range(3)))
  assert sy.simplify(gauge+3*a0*((g[r]-g[s])*C)[alpha,b])==0
  assert shift==0
  for mu in range(4):
   lit=sum(Fp[a]*Fij[i,j][a]*(g[i]*g[j]*g[mu])[alpha,t]*C[b,t] for i,j,a,t in product(range(4),range(4),range(3),range(4)))
   expected=-sum(sum(Fp[a]*Fij[i,j][a] for a in range(3))*(g[i]*g[j]*g[mu]*C)[alpha,b] for i,j in product(range(4),repeat=2))
   assert sy.simplify(lit-expected)==0
   nt+=1
print("PASS",nt,"literal same-chiral gauge/shift/current matrix contacts at all six faces")
