from fractions import Fraction as F
from random import Random
R=Random(29)
def mat():return [[F(R.randint(-4,4),5) for j in range(3)]for i in range(3)]
def mul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(3))for j in range(3)]for i in range(3)]
def sub(A,B):return [[a-b for a,b in zip(x,y)]for x,y in zip(A,B)]
def norm(A):return max(sum(abs(x)for x in row)for row in A)
def pr(A):
 C=[[F(i==j)for j in range(3)]for i in range(3)]
 for X in A:C=mul(C,X)
 return C
for _ in range(500):
 A=[mat()for i in range(4)]; B=[mat()for i in range(4)]
 D=sub(pr(A),pr(B))
 T=[[F(0)for _ in range(3)]for _ in range(3)]
 price=F(0)
 for j in range(4):
  C=A[:j]+[sub(A[j],B[j])]+B[j+1:]
  X=pr(C)
  T=[[x+y for x,y in zip(a,b)] for a,b in zip(T,X)]
  q=F(1)
  for X in C:q*=norm(X)
  price+=q
 assert D==T and norm(D)<=price
 c=F(R.randint(-30,30),11); x=[F(R.randint(-10,10),10)for _ in range(3)]; y=[F(R.randint(-10,10),10)for _ in range(3)]
 assert abs(c*sum(a*b for a,b in zip(x,y)))<=3*abs(c)
 # signed regional telescopes preserve original complete coefficient
 states=[F(R.randint(-20,20),7)for _ in range(10)]
 assert sum(a-b for a,b in zip(states,states[1:]))==states[0]-states[-1]
print('PASS 500 exact rational ordered block telescopes, complete scalar unit sums, and regional telescopes (induced infinity norm diagnostic; paper uses color op norm).')
