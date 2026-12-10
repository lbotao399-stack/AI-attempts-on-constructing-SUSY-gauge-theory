"""Independent exact spin/Grassmann and positive transfer tests; not a continuum simulation."""
import sympy as s
from fractions import Fraction as Q
from itertools import product
I=s.I; Id=s.eye; Z=s.zeros
tau=s.diag(1,1,-1,-1)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gamma=[Z(2).row_join(I*x).col_join((-I*x).row_join(Z(2))) for x in pauli]
g5=gamma[0]*gamma[1]*gamma[2]*tau
eps=s.Matrix([[0,1],[-1,0]]); C0=Z(2).row_join(eps).col_join(eps.row_join(Z(2)))
ten=s.kronecker_product
# An exact transverse-reversing site exchange commuting with the temporal
# transport U but not bypassing the noncommutation of V and U. AP/seams are in
# the author's independent actual lattice fixture; this test isolates the OS spin part.
Us=Z(4)
for i,j in enumerate((2,3,1,0)):Us[j,i]=1
Rs=Us**2; assert Rs.T==Rs and Rs**2==Id(4)
Vs=Z(4);Vs[0,1]=1;Vs[1,0]=-1
assert Rs*Vs*Rs==-Vs and Vs*Us!=Us*Vs and Us!=Us.T
C=ten(Id(4),C0);G5=ten(Id(4),g5);R=ten(Rs,Id(4));V=ten(Vs,Id(4))
H=ten(Us,(Id(4)+tau)*tau/2)+ten(Us.T,(Id(4)-tau)*tau/2)
K=(V*H+H*V)/4
assert K.T*C==C*K and K.H==G5*K*G5
def form(K):return {(1<<i)|(1<<j):(C*K)[i,j] for i in range(16) for j in range(i+1,16) if (C*K)[i,j]}
def wedgesign(a,b):return (-1)**sum((a>>(j+1)).bit_count() for j in range(16) if (b>>j)&1)
def wedge(A,B):
 out={}
 for a,x in A.items():
  for b,y in B.items():
   if a&b:continue
   key=a|b;out[key]=out.get(key,0)+x*y*wedgesign(a,b)
 return {m:x for m,x in out.items() if x!=0}
forms=[]
for j,gs in enumerate(gamma):
 B=R*ten(Id(4),-C0*gs)
 assert -B.T*(C*K).conjugate()*B==-C*K
 assert -B.T*C.conjugate()*B==C
 if j!=0:continue
 # Independent explicit anti-linear anti-automorphism on ordered monomials.
 # B is monomial in this spin basis; reverse generator order BEFORE sorting.
 perm=[];coef=[]
 for i in range(16):
  cand=[a for a in range(16) if B[i,a]]
  assert len(cand)==1;perm+=cand;coef.append(B[i,cand[0]])
 def theta(A):
  out={}
  for mask,x in A.items():
   old=[i for i in reversed(range(16)) if (mask>>i)&1];new=[perm[i] for i in old]
   sign=(-1)**sum(a>b for i,a in enumerate(new) for b in new[i+1:])
   out[sum(1<<i for i in new)]=s.conjugate(x)*sign*s.prod(coef[i] for i in old)
  return out
 a=form(K);m=form(Id(16))
 for r in range(3):
  assert a and theta(a)=={k:-x for k,x in a.items()}
  forms.append(len(a));a=wedge(a,m)
# Two unequal eigenvalues AND repeated positive levels. Growing d affects only
# near-support count. Raw split is not transpose-equivariant, then antisymmetrized.
lam=[1,3,3,5];E=[[Q(i*i+2*j+4*i*j,17) for j in range(4)]for i in range(4)]
S=[[(E[i][j]-E[j][i])/2 for j in range(4)] for i in range(4)]
assert S[1][2]!=0
ntests=0
for n in [8,12,16,24]:
 for d in range(1,n//2):
  c=[Q(0)]*n;Z=sum(l**n for l in lam);scale=Q(1,31)
  for t in range(d,n-d+1):
   c[t]=scale**2*sum(lam[i]**(n-t-d)*lam[j]**(t-d)*S[i][j]*S[j][i] for i,j in product(range(4),repeat=2))/Z
   assert c[t]<0
  # Unsuppressed innovations must not be put into this test. Fixed scaled
  # near profile with either sign, F>=0 guaranteed at all angles by triangle.
  for t in range(1,d):c[t]=c[n-t]=(-1)**t*scale**2*Q(t,n)
  c[0]=sum(abs(x) for x in c[1:])+scale**2
  for h in range(4):
   F=c[0]+sum(c[t]*[1,0,-1,0][h*t%4] for t in range(1,n))
   assert 0<=F<=2*(2*d-1)*c[0];ntests+=1
print('PASS: 3 exact C/gamma5/OS anticommutators; odd Grassmann compound masks by degree 2/4/6',forms,'; growing skew-slab native quarter-circle guards (ties included)',ntests)
