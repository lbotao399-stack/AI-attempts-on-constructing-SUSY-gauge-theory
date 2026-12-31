"""Exact rational arbitrary component normalization/event and grouped-gate controls."""
from fractions import Fraction as F
from random import Random
from itertools import combinations,product
r=Random(14320805)

def tr(A):return list(map(list,zip(*A)))
def mm(A,B):
 return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def mv(A,v):return [sum(x*y for x,y in zip(row,v)) for row in A]
def inv(A):
 n=len(A);B=[list(v)+[F(i==j) for j in range(n)] for i,v in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n) if B[j][i]);B[i],B[j]=B[j],B[i]
  q=B[i][i];B[i]=[x/q for x in B[i]]
  for j in range(n):
   if j==i:continue
   q=B[j][i];B[j]=[a-q*b for a,b in zip(B[j],B[i])]
 return [v[n:] for v in B]
def b(A,I,J):return [[A[i][j] for j in J] for i in I]
def row(A):return max(sum(abs(x) for x in a) for a in A)
def norm2(v):return sum(x*x for x in v)

for _ in range(240):
 n=r.randrange(2,8)
 X=[[F(r.randrange(-2,3),3) for j in range(n)] for i in range(n)]
 K=mm(X,tr(X))
 for i in range(n):K[i][i]+=1
 T=sorted(r.sample(range(n),r.randrange(1,n)));G=[i for i in range(n) if i not in T]
 KG=b(K,G,G); KT=b(K,G,T); M=mm(inv(KG),KT)
 M=[[-x for x in a] for a in M]
 A=max(1,row(M),row(tr(M)))
 R=F(r.randrange(1,20))
 rr=R/(8*(1+A))
 S={i for i in range(len(T)) if r.randrange(2)}
 small=[F(r.randrange(-4,5),4)*rr if i not in S else F(0) for i in range(len(T))]
 large=[F(r.choice([-1,1]))*(rr+R*F(r.randrange(1,5),4)) if i in S else F(0) for i in range(len(T))]
 u=mv(M,small);v=mv(M,large)
 assert max(abs(x) for x in u)<=R/8
 assert max(abs(x) for x in large)<=2*R
 assert norm2(v)<=A*A*norm2(large)<=4*A*A*R*R*len(S)
 Q=sum(x*y for x,y in zip(v,mv(KG,v)))
 assert Q<=row(KG)*norm2(v)<=4*row(KG)*A*A*R*R*len(S)
 # Check actual conditional precision and residual block.
 C=inv(K); CT=inv(b(C,T,T))
 D=mm(mm(b(C,G,T),CT),b(C,T,G))
 residual=[[x-y for x,y in zip(a,c)] for a,c in zip(b(C,G,G),D)]
 assert residual==inv(KG)
print("PASS 240 true precision shell mean split and Schur charge")

# Rational surrogate q=e^{-R²}; interpolation powers avoid floating exp.
for _ in range(1500):
 c1=r.randrange(1,9); c2=r.randrange(1,15)
 k=2*((c1+c2)//c1+2) # even k and c2/k <= (1-1/k)c1-c1/2
 assert c2-(k-1)*c1<=-k*c1//2
 q=F(r.randrange(1,10),10); p=F(r.randrange(1,11),10)
 m=r.randrange(1,6); ns=r.randrange(0,8)
 A=F(r.randrange(1,8),2)
 s=F(r.randrange(1,9),4)
 x=min(A*p*q**(-c2*ns),A*q**(c1*ns))
 assert x**k<=A**k*p*q**(k*c1*ns//2)
 # contour q_event^(1/4) and scalar prefactor commute exactly by 4k powers.
 if s>0:
  pg=x/s
  assert s**(4*k)*pg**k==s**(3*k)*x**k
print("PASS 1500 same-event large-shell interpolation and true normalization powers")

for _ in range(400):
 n=r.randrange(1,16);D=F(r.randrange(1,8),120)
 assert 1/(1-D)<=1+2*D
 # genuine per-coordinate product lower, not claim whole giant cube has high probability
 m=r.randrange(1,301)
 assert (1-D)**(-n*m)<=(1+2*D)**(n*m)
 w=F(r.randrange(0,4),40);s=r.randrange(0,10)
 ss=sum(w**k for k in range(s+1) for _ in combinations(range(s),k))
 assert ss==(1+w)**s
print("PASS 400 arbitrary-size per-coordinate mass cost and exact shell subset sum")

for _ in range(1000):
 a=F(r.randrange(1,20),10);z=F(r.randrange(1,8),100)
 p=r.randrange(1,16)
 assert (a+z)**p-a**p<=p*z*(a+z)**(p-1)
 q=F(r.randrange(1,10),10);weight=F(r.randrange(1,8))
 k=1
 while weight*q**k>=F(1,4):k+=1
 assert weight*q**k<F(1,4)
 # convex symmetry shift lower uses rational exp-linear proxy t + t^-1 >= 2
 t=F(r.randrange(1,20),r.randrange(1,20))
 assert (t+1/t)/2>=1
print("PASS 1000 grouped kernel long containment, strict-power choice and symmetric tilt")

for _ in range(120):
 n=r.randrange(1,18)
 L=[[F(r.randrange(-5,6),4) if abs(i-j)<=1 else F(0) for j in range(n)] for i in range(n)]
 A=row(L);zz=[F(r.randrange(-5,6),5) for i in range(n)]
 assert max(abs(x) for x in mv(L,zz))<=A*max(abs(x) for x in zz)
print("PASS 120 uniform row-square-root cube containment fixtures")
