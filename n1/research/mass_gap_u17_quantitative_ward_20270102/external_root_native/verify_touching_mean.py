from fractions import Fraction as F
from random import Random
R=Random(423)
def gram(L,f,O):
 return ([[F(i==j)+sum(r[i]*r[j]for r in L)for j in O]for i in O],
 [sum(r[i]*s for r,s in zip(L,f))for i in O])
def solve(A,b):
 n=len(A);W=[a+[x] for a,x in zip(A,b)]
 for k in range(n):
  d=W[k][k];W[k]=[a/d for a in W[k]]
  for j in range(n):
   if j!=k:
    d=W[j][k];W[j]=[a-d*b for a,b in zip(W[j],W[k])]
 return [a[-1]for a in W]
for _ in range(300):
 L=[[F(R.randint(-2,2),7)if R.random()<.3 else F(0)for i in range(9)]for j in range(12)]
 f=[F(R.randint(-4,4),9)for _ in L];O=sorted(R.sample(range(9),3))
 T=[i for i,r in enumerate(L)if any(r[j]for j in O)]
 A,b=gram(L,f,O);B,c=gram([L[i]for i in T],[f[i]for i in T],O)
 assert A==B and b==c and solve(A,b)==solve(B,c)
print('PASS 300 exact rational principal-window mean restrictions to actual structurally touching rows.')
