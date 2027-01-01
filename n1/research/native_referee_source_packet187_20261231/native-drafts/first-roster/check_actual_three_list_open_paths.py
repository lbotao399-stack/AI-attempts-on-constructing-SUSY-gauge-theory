from fractions import Fraction as F
from itertools import product
from random import Random
R=Random(432)
def mat(a,b):return [[F(R.randint(-3,3),5)for j in range(b)]for i in range(a)]
def mul(A,B):return [[sum(a*b for a,b in zip(row,col))for col in zip(*B)]for row in A]
n=0
for f,g,j in product(range(1,4),repeat=3):
 s=5*f
 for trial in range(4):
  AF,B,AG,H,K,T,X,Y=mat(j,f),mat(f,f),mat(j,g),mat(g,g),mat(f,j),mat(g,j),mat(f,s),mat(s,f)
  pe=mul(mul(T,AF),X)
  he=mul(Y,mul(mul(mul(B,K),AG),H))
  for i,o in product(range(s),range(g)):
   p=sum(T[o][k]*AF[k][r]*X[r][i]for k,r in product(range(j),range(f)))
   h=sum(Y[i][r]*B[r][r2]*K[r2][k]*AG[k][q]*H[q][o]for r,r2,k,q in product(range(f),range(f),range(j),range(g)))
   assert p==pe[o][i] and h==he[i][o]
   n+=1
print('PASS',n,'exact literal open particle/hole compressed-end products, no conjugation of continued removal row')
