from fractions import Fraction as F
from random import Random
from itertools import product
R=Random(432)
def wedge(A,B):
 C={}
 for a,x in A.items():
  for b,y in B.items():
   if set(a)&set(b):continue
   c=tuple(sorted(a+b));s=(-1)**sum(i>j for i in a for j in b)
   C[c]=C.get(c,0)+x*y*s
 return {k:v for k,v in C.items()if v}
def add(A,B):
 C=A.copy()
 for k,v in B.items():C[k]=C.get(k,0)+v
 return {k:v for k,v in C.items()if v}
def graph(a,g):return {(i,g+j):sum(a[i,j])for i,j in product(range(g),repeat=2)}
def matmul(A,B):return [[sum(a*b for a,b in zip(row,col))for col in zip(*B)]for row in A]
count=0
for n in range(1,5):
 for _ in range(50):
  a={(i,j):[F(R.randrange(-2,3),5)for _ in range(R.randrange(1,4))] for i,j in product(range(n),repeat=2)}
  b={(i,j):[F(R.randrange(-2,3),7)for _ in range(R.randrange(1,4))] for i,j in product(range(n),repeat=2)}
  U=[[sum(a[i,j]) for j in range(n)]for i in range(n)]
  V=[[sum(b[i,j]) for j in range(n)]for i in range(n)]
  exact=sum(matmul(U,V)[i][i]for i in range(n))
  closed=sum(x*y for i,j in product(range(n),repeat=2)for x in a[i,j]for y in b[j,i])
  assert exact==closed
  X={():F(1)}
  for (i,j),l in a.items():
   for x in l:X=wedge(X,{():F(1),(i,n+j):x})
  Y={():F(1)};D=graph(a,n)
  from math import factorial
  P=Y.copy()
  for k in range(1,n+1):
   P=wedge(P,D);Y=add(Y,{w:v/F(factorial(k))for w,v in P.items()})
  assert X==Y
  count+=1
print('PASS',count,'actual rooted graph path exponent product and closed scalar trace with every intermediate path')
