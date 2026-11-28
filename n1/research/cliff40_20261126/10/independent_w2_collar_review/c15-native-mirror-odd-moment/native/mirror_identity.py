from fractions import Fraction as F
from itertools import product
def diag(a):return ((a,0),(0,a))
def add(a,b):return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))
def neg(a):return tuple(tuple(-x for x in u) for u in a)
def sub(a,b):return add(a,neg(b))
def tr(a):return a[0][0]+a[1][1]
def adj(a):return tuple(zip(*a))
def mul2(a,b):return tuple(tuple(sum(x*y for x,y in zip(u,v)) for v in zip(*b)) for u in a)
def mul(*xs):
  p=xs[0]
  for a in xs[1:]:p=mul2(p,a)
  return p
def inv(a):
  (x,y),(z,t)=a
  d=x*t-y*z
  return ((F(t,d),F(-y,d)),(F(-z,d),F(x,d)))
g=((1,0),(0,-1))
h=((0,1),(1,0))
for i,j,k in product(range(1,4),repeat=3):
  L=((2+i,k),(-k,4+j)); Lt=mul(h,L,h); x=inv(L); xt=inv(Lt)
  D=sub(Lt,L); Q=diag(F(i,3)); Qt=diag(F(j+1,5))
  T=mul(Q,x,D,xt,adj(Qt))
  C1=mul(sub(Q,Qt),xt,adj(Qt)); C2=mul(Q,x,adj(sub(Q,Qt)))
  B,Bt=mul(Q,x,adj(Q)),mul(Qt,xt,adj(Qt))
  assert sub(B,Bt)==add(add(T,C1),C2)
  assert tr(mul(g,T))==tr(mul(adj(mul(x,adj(Q))),g,D,xt,adj(Qt)))
  if i==j==k==1:
    assert tr(mul(g,sub(B,Bt)))!=tr(mul(g,T)) # moving-Q contact not generally optional
print('27/27 exact moving-source and gamma5 identities; structural unit check only')
