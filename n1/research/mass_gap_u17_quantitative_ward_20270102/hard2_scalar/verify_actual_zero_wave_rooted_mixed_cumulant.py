"""Exact normalized Gaussian/color mixed algebra and principal-window sign diagnostics."""
from fractions import Fraction as F
from random import Random
from itertools import permutations, product
from functools import lru_cache
R=Random(20270102)
def eps(p):return (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
# Two active links, two external coarse links, each complete adjoint color.
# Exact signed cubic monomials in 12 physical slots; invariant bracket tensor.
def cubic():
 out=[]
 for links in ((0,1,2),(0,2,3),(1,2,3),(0,1,3)):
  c=F(R.randrange(-5,6),7)
  out += [(tuple(3*l+b for l,b in zip(links,p)),c*eps(p)) for p in permutations(range(3))]
 return out
def grad(P,x,i):return sum(c*sum(prod(x[j] for k,j in enumerate(m) if k!=r) for r,k in enumerate(m) if k==i) for m,c in P)
def prod(A):
 v=F(1)
 for a in A:v*=a
 return v
def evalp(P,x):return sum(c*prod(x[i] for i in m) for m,c in P)
for _ in range(150):
 a,b=F(R.randrange(2,7)),F(R.randrange(-1,2));d=F(R.randrange(2,7));det=a*d-b*b;C=[[d/det,-b/det],[-b/det,a/det]]
 beta=F(R.randrange(2,15),3);cov=lambda i,j: C[i//3][j//3]/beta if i<6 and j<6 and i%3==j%3 else F(0)
 x=[F(R.randrange(-5,6),11) for i in range(12)];wa=[F(R.randrange(-8,9),13) for i in range(6)]
 # True invariant cubic test polynomial.
 S3=cubic();E3=cubic();R3=S3+[(m,-c) for m,c in E3]
 W1=[((i,),v) for i,v in enumerate(wa)] + [((i,),F(R.randrange(-7,8),17)) for i in range(6,12)]
 W2=[((R.randrange(12),R.randrange(12)),F(R.randrange(-5,6),9)) for _ in range(15)]
 @lru_cache(None)
 def moment(m):
  if not m:return F(1)
  i=m[0];tail=m[1:]
  return x[i]*moment(tail)+sum(cov(i,j)*moment(tail[:k]+tail[k+1:]) for k,j in enumerate(tail))
 def E(P):return sum(c*moment(m) for m,c in P)
 def mult(A,B):return [(m+n,c*d) for m,c in A for n,d in B]
 # exact tadpole in every possible differentiated physical context
 for i in range(6):
  gt=[(m[:k]+m[k+1:],c) for m,c in R3 for k,j in enumerate(m) if i==j]
  assert E(gt)==grad(R3,x,i)
 def Cmul(v):return [sum(C[i//3][j//3]*v[j] for j in range(6) if j%3==i%3) for i in range(6)]
 nu=[-a for a in Cmul([grad(E3,x,i) for i in range(6)])]
 a2=[-a for a in Cmul([grad(S3,x,i) for i in range(6)])]
 mixed=beta*(E(mult(W1,R3))-E(W1)*E(R3));want=sum(w*v for w,v in zip(wa,Cmul([grad(R3,x,i) for i in range(6)])))
 assert mixed==want and sum(w*v for w,v in zip(wa,nu))-mixed==sum(w*v for w,v in zip(wa,a2))
 actual=E(W1)+E(W2)+sum(w*v for w,v in zip(wa,nu))-mixed+(E(mult(W1,W1))-E(W1)**2)/2
 finiteconst=sum(c*cov(m[0],m[1]) for m,c in W2)+sum(wa[i]*wa[j]*cov(i,j)/2 for i in range(6) for j in range(6))
 expected=evalp(W1,x)+evalp(W2,x)+sum(w*v for w,v in zip(wa,a2))+finiteconst
 assert actual==expected
# Exact principal discrepancy sign for real SPD matrices.
def inv(A):
 n=len(A);B=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for i in range(n):
  assert B[i][i]!=0;v=B[i][i];B[i]=[x/v for x in B[i]]
  for j in range(n):
   if j==i:continue
   v=B[j][i];B[j]=[a-v*b for a,b in zip(B[j],B[i])]
 return [b[n:] for b in B]
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
for _ in range(100):
 n=6;k=4;G=[[F(R.randrange(-3,4)) for j in range(n)] for i in range(n)]
 A=[[sum(G[a][i]*G[a][j] for a in range(n))+F(1 if i==j else 0) for j in range(n)] for i in range(n)]
 E=[[F(1 if i==j else 0,11) for j in range(k)] for i in range(k)];Ai=[[A[i][j]+E[i][j] for j in range(k)] for i in range(k)]
 r=mv(inv(A),[F(j==1) for j in range(n)]);ri=mv(inv(Ai),[F(j==1) for j in range(k)])
 ext=mv([row[k:] for row in A[:k]],r[k:]);err=mv(E,r[:k]);rhs=mv(inv(Ai),[b-a for a,b in zip(ext,err)])
 assert [a-b for a,b in zip(r[:k],ri)]==rhs
print('PASS 150 complete invariant color/actual-sign Gaussian mixed covariances and rooted quadratic+constant ledgers, 100 exact principal-window discrepancy signs')
