"""Exact periodic forest face and finite weighted trace/row checks."""
from itertools import product
from random import Random
from fractions import Fraction as F
r=Random(20270102)
for n in (2,3,4):
 V=list(product(range(n),repeat=4));E=[(x,j) for x in V for j in range(4)]
 def step(x,j):
  y=list(x);y[j]=(y[j]+1)%n;return tuple(y)
 root={x:x for x in V}
 def find(x):
  while root[x]!=x:x=root[x]
  return x
 T=set();r.shuffle(E)
 for x,j in E:
  a,b=find(x),find(step(x,j))
  if a!=b:root[a]=b;T.add((x,j))
 for x in V:
  for i in range(4):
   for j in range(i+1,4):
    P={(x,i),(step(x,i),j),(step(x,j),i),(x,j)}
    assert len(P)==4 and not P<=T
for _ in range(120):
 m=12;n=18;W=[F(r.randrange(0,7),10) for j in range(m)]
 B=[[F(0) for j in range(n)] for i in range(m)]
 for i in range(m):
  for j in r.sample(range(n),4):B[i][j]=F(r.choice((-1,1)))
 D=max(sum(abs(B[i][j]) for i in range(m)) for j in range(n))
 A=[[sum(W[i]*B[i][j]*B[i][k] for i in range(m)) for k in range(n)] for j in range(n)]
 assert sum(A[j][j] for j in range(n))<=4*sum(W)
 assert max(sum(abs(v) for v in row) for row in A)<=4*D*max(W)
 x=[F(r.randrange(-5,6),3) for j in range(n)]
 assert sum(A[j][k]*x[j]*x[k] for j in range(n) for k in range(n))==sum(W[i]*sum(B[i][j]*x[j] for j in range(n))**2 for i in range(m))
for _ in range(100):
 w=F(r.randrange(0,9),8)
 direct=[F(r.randrange(-9,10),11) for c in range(3)]
 sec=[F(r.randrange(-9,10),11) for c in range(3)]
 msec=[F(r.randrange(-9,10),11) for c in range(3)]
 sel=r.randrange(2)
 neg=-sel*w*(sum(t*t for t in direct)+sum(t*t for t in sec))/2
 mean=sel*w*(sum(t*t for t in direct)+sum(t*t for t in msec))/2
 assert neg+mean==sel*w*(sum(t*t for t in msec)-sum(t*t for t in sec))/2
print("PASS periodic n>1 forest face allocation and 120 exact weighted quadratic trace/row/PSD checks and 100 exact selected-parent constant-direct cancellations")
