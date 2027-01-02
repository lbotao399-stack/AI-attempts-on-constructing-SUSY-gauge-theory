from fractions import Fraction as Q
from random import Random
from itertools import product
r=Random(711)
def mul(a,b):
 a0,a1,a2,a3=a;b0,b1,b2,b3=b
 return (a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def randU():
 v=[Q(r.randrange(-4,5),7)for _ in range(3)];s=sum(x*x for x in v)
 return ((1-s)/(1+s),*(2*x/(1+s)for x in v))
def adj(a,b):return mul(mul(a,b),inv(a))
def trace_ad(a):return 4*a[0]**2-1
n=0
for _ in range(200):
 U=[randU()for i in range(4)];g=[randU()for i in range(4)]
 up=[mul(mul(g[i],U[i]),inv(g[(i+1)%4]))for i in range(4)]
 def pr(ls):
  v=(Q(1),Q(0),Q(0),Q(0))
  for x in ls:v=mul(v,x)
  return v
 assert pr(up)==adj(g[0],pr(U))
 assert trace_ad(pr(up))==trace_ad(pr(U))
 # transported SAME endpoint flat scalar is covariant, naked scalar is not.
 a,b=randU(),randU();P=randU()
 assert mul(mul(a,P),inv(b))!=P or a==b
 n+=1
# Neumann jet of mutually noncommuting matrices: E has zero constant;
# coefficients of order≤2 absent in E^m for m≥3.
D=5
def zero():return [[Q(0)for j in range(2)]for i in range(2)]
def eye():return [[Q(i==j)for j in range(2)]for i in range(2)]
def mm(A,B):return [[sum(A[i][k]*B[k][j]for k in range(2))for j in range(2)]for i in range(2)]
def pm(A,B):
 C=[zero()for i in range(D+1)]
 for d in range(D+1):
  for k in range(d+1):
   P=mm(A[k],B[d-k])
   for i,j in product(range(2),repeat=2):C[d][i][j]+=P[i][j]
 return C
E=[zero()]+[[[Q(r.randrange(-4,5),7)for _ in range(2)]for _ in range(2)]for k in range(D)]
P=[eye()]+[zero()for _ in range(D)]
for m in range(1,7):
 P=pm(P,E)
 assert all(P[d]==zero()for d in range(min(m,D+1)))
 n+=min(m,D+1)
print("PASS",n,"exact closed-trace covariance and noncommuting residual jet checks")
