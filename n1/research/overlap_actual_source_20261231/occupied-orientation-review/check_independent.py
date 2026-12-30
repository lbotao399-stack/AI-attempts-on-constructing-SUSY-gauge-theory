from itertools import permutations
from fractions import Fraction as Q
from math import factorial, prod
from random import Random
r=Random(1655)
def mul(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   s=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   c[i|j]=c.get(i|j,0)+s*x*y
 return {i:x for i,x in c.items() if x}
def add(a,b):
 c=a.copy()
 for i,x in b.items():c[i]=c.get(i,0)+x
 return c
def sign(p):return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
count=0
for n in range(7):
 for case in range(5):
  A=[[r.randrange(-2,3) if case else 0 for j in range(n)] for i in range(n)]
  h={}
  for i in range(n):
   for j in range(n):h=add(h,mul({1<<i:Q(A[i][j],2)},{1<<j:1}))
  g={0:1};p={0:1}
  for k in range(1,n+1):p=mul(p,h);g=add(g,{i:x/factorial(k) for i,x in p.items()})
  for k in range(n+3):
   f=[[r.randrange(-2,3) for i in range(n)] for j in range(k)]
   if case==1 and k>=2:f[1]=f[0]
   u={0:1}
   for a in f:u=mul(u,{1<<i:x for i,x in enumerate(a)})
   actual=mul(g,u).get((1<<n)-1,0);formula=0
   if k<=n and (n-k)%2==0:
    d=(n-k)//2
    formula=Q(sum(sign(z)*prod(f[j][z[j]] for j in range(k))*prod(A[z[k+2*j]][z[k+2*j+1]] for j in range(d)) for z in permutations(range(n))),2**d*factorial(d))
   assert actual==formula,(n,k,case,actual,formula)
   count+=1
print('exact all-degree arbitrary/singular/repeated row cases',count)
C=[[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]]
for u in (0,1):
 p=[u,u,1-u,1-u]
 assert 3*sum(C[i][j]*p[j]*C[j][i] for i in range(4) for j in range(4))==-6
 assert 3*sum(C[i][j]*p[j]*C[i][j] for i in range(4) for j in range(4))==6
print('reversed pair contact mutation rejected for both chiral projections')
