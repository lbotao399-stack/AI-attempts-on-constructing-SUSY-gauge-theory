from fractions import Fraction as F
from random import Random
R=Random(174)
def mm(A,B):return [[sum(a*b for a,b in zip(row,col))for col in zip(*B)]for row in A]
def tr(A):return list(map(list,zip(*A)))
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,x):return [[x*y for y in a]for a in A]
def inv(A):
 n=len(A);B=[list(a)+[F(i==j)for j in range(n)]for i,a in enumerate(A)]
 for k in range(n):
  j=next(j for j in range(k,n)if B[j][k]);B[k],B[j]=B[j],B[k]
  d=B[k][k];B[k]=[x/d for x in B[k]]
  for j in range(n):
   if j!=k:
    d=B[j][k];B[j]=[x-d*y for x,y in zip(B[j],B[k])]
 return [a[n:]for a in B]
def mat(n,m):return [[F(R.randint(-5,5),7)for _ in range(m)]for _ in range(n)]
for _ in range(100):
 X=mat(4,4)
 # invertible exact rectangle by adding diagonal dominance
 for j in range(4):X[j][j]+=10
 A=[a[:2]for a in X];B=[a[2:]for a in X]
 R0=inv(mm(X,tr(X)))
 assert mm(mm(tr(B),R0),A)==[[0,0],[0,0]]
 H1=mat(4,4);H2=mat(4,4)
 R1=scale(mm(mm(R0,H1),R0),-1)
 R2=add(mm(mm(mm(mm(R0,H1),R0),H1),R0),scale(mm(mm(R0,H2),R0),-1))
 H0=mm(X,tr(X))
 assert add(mm(H0,R1),mm(H1,R0))==[[0]*4 for _ in range(4)]
 assert add(add(mm(H0,R2),mm(H1,R1)),mm(H2,R0))==[[0]*4 for _ in range(4)]
print('PASS 100 exact rational complete flat rectangle cross-orthogonality and inverse degree1/2 identities.')
