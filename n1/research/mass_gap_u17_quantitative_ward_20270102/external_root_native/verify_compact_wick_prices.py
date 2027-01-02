from random import Random
from fractions import Fraction as Q
r=Random(432)
# Exact quadratic color products and complete paired powers.
def mul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def absM(A):return [[abs(x) for x in row] for row in A]
def add(A,B):return [[A[i][j]+B[i][j] for j in range(3)] for i in range(3)]
def scale(A,s):return [[s*x for x in row] for row in A]
def leAbs(A,P):return all(abs(A[i][j])<=P[i][j] for i in range(3) for j in range(3))
I=[[Q(int(i==j)) for j in range(3)] for i in range(3)]
for _ in range(1000):
 A=[[Q(r.randrange(-9,10),7) for _ in range(3)] for _ in range(3)]
 B=[[Q(r.randrange(-9,10),11) for _ in range(3)] for _ in range(3)]
 P=absM(A);Qp=absM(B)
 assert leAbs(mul(A,B),mul(P,Qp))
 # grouped raw-minus-flat residual at one actual matched path
 E=add(A,scale(B,-1));EP=add(P,Qp)
 assert leAbs(E,EP)
 n=r.randrange(7); raw=I; price=I
 for k in range(n):raw=mul(raw,E);price=mul(price,EP)
 assert leAbs(raw,price)
 # projected color tensor based values <=1 and transporter entries <=1.
 cs=range(9)
 tensor=[[[Q(r.randrange(-9,10),5) for _ in range(3)] for _ in range(3)] for _ in cs]
 vals=[Q(r.randrange(-10,11),10) for _ in cs]
 U=[[Q(r.randrange(-10,11),10) for _ in range(3)] for _ in range(3)]
 X=[[sum(vals[k]*tensor[k][i][j] for k in cs) for j in range(3)] for i in range(3)]
 for i,row in enumerate(mul(X,U)):
  for val in row: assert abs(val)<=sum(abs(tensor[k][i][e]) for k in cs for e in range(3))
print('PASS: 1000 finite positive color product, actual grouped residual/power and fixed projected tensor compact inequalities')
