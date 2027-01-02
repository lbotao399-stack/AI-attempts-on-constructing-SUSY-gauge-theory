"""Exact signed lifted swap/stokes/short plaquette moment diagnostics."""
from fractions import Fraction as F
from random import Random
from itertools import product
r=Random(20270102)
def shift(x,i,s):
 y=list(x);y[i]+=s;return tuple(y)
for _ in range(120):
 f={(i,j):F(r.randrange(-7,8),11) for i in range(4) for j in range(i+1,4)}
 def flux(i,j):return f[i,j] if i<j else -f[j,i] if i>j else F(0)
 def A(x,j):return sum(x[i]*flux(i,j) for i in range(j))
 def path(x,p):
  q=F(0)
  for i,s in p:
   z=shift(x,i,s)
   q+=A(x if s==1 else z,i)*s
   x=z
  return q,x
 def route(x):return [(j,1 if a>=0 else -1) for j,a in enumerate(x) for k in range(abs(a))]
 def row(x,s):
  y=shift(x,*s)
  return path(x,[s])[0]-path((0,0,0,0),route(y))[0]+path((0,0,0,0),route(x))[0]
 x=tuple(r.randrange(-4,5) for j in range(4))
 for i,j,s,t in product(range(4),range(4),(-1,1),(-1,1)):
  p=[(i,s),(j,t)]
  assert path(x,p)[0]-path(x,p[::-1])[0]==s*t*flux(i,j)
  # Actual signed plaquette curl of lifted axial residual.
  if i!=j:
   X=shift(x,i,s);Y=shift(x,j,t);Z=shift(X,j,t)
   assert row(x,(i,s))+row(X,(j,t))+row(Z,(i,-s))+row(Y,(j,-t))==s*t*flux(i,j)
 tail=[(r.randrange(4),r.choice((-1,1))) for k in range(7)]
 i,s=r.randrange(4),r.choice((-1,1))
 assert path(x,[(i,s)]+tail)[0]-path(x,tail+[(i,s)])[0]==sum(s*t*flux(i,j) for j,t in tail)
print("PASS 7680 signed swap, 5760 short-loop tests +120 signed tail stokes, exact lifted affine coordinates")
