"""Exact local 3D cube linear curl/axial fold and shadow recurrence diagnostics.
No periodic winding or actual native coefficient-generation claim.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
r=Random(20270102)
vs=list(product(range(2),repeat=3))
def step(x,j):
 y=list(x);y[j]+=1;return tuple(y)
es=[(x,j) for x in vs for j in range(3) if x[j]==0]
ps=[(x,i,j) for x in vs for i in range(3) for j in range(i+1,3) if x[i]==x[j]==0]
def curl(A,x,i,j):return A[x,i]+A[step(x,i),j]-A[step(x,j),i]-A[x,j]
def tree_primitive(A,x):
 z=(0,0,0);v=F(0)
 for j in range(3):
  if x[j]:v+=A[z,j];z=step(z,j)
 return v
for _ in range(80):
 A={e:F(r.randrange(-8,9),7) for e in es}
 g={x:tree_primitive(A,x) for x in vs}
 Aax={(x,j):v+g[x]-g[step(x,j)] for (x,j),v in A.items()}
 assert all(tree_primitive(Aax,x)==0 for x in vs)
 for x,i,j in ps:assert curl(Aax,x,i,j)==curl(A,x,i,j)
 def axial_from_curls(x,j):
  xx,y,z=x
  if j==0:
   return -sum(curl(A,(xx,k,0),0,1) for k in range(y))-sum(curl(A,(xx,y,k),0,2) for k in range(z))
  if j==1:return -sum(curl(A,(xx,y,k),1,2) for k in range(z))
  return F(0)
 assert all(axial_from_curls(x,j)==v for (x,j),v in Aax.items())
 # Every local quadratic curvature polynomial has equal actual link value.
 coeff=[F(r.randrange(-4,5),11) for _ in range(len(ps)**2)]
 def Q(B):
  z=[curl(B,*p) for p in ps]
  return sum(c*z[i]*z[j] for c,(i,j) in zip(coeff,product(range(len(ps)),repeat=2)))
 assert Q(Aax)==Q(A)
# Exact two-term moment compensation including nonzero moment error.
for _ in range(120):
 a=[F(r.randrange(-5,6),7) for j in range(5)]
 p=[F(r.randrange(-5,6),9) for j in a];q=[F(r.randrange(-5,6),9) for j in a]
 p0,q0=F(3,11),F(5,13);eps=sum(a)
 assert sum(x*y*z for x,y,z in zip(a,p,q))==sum(x*(y*z-p0*q0) for x,y,z in zip(a,p,q))+eps*p0*q0
# strict margin arithmetic, not an actual chosen physical delay.
for _ in range(40):
 q=F(r.randrange(1,8),40); eps=(F(1,4)-q)/2
 assert q+eps<F(1,4)
 A=F(0);B=F(13,7)
 for s in range(20):
  A=B+(q+eps)*A
  assert A<=4*B/3
print("PASS 80 exact closed-curl local quadratic checks, 120 residual-moment identities, 40 shadow radius margins")
