#!/usr/bin/env python3
"""Exact finite quaternion/path and exterior-reference controls.
These are algebra checks, not numerical October stationarity tests."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from collections import defaultdict
rng=Random(1639)
ONE=(F(1),F(0),F(0),F(0))
def add(q,r):return tuple(a+b for a,b in zip(q,r))
def scale(q,k):return tuple(k*a for a in q)
def sub(q,r):return add(q,scale(r,-1))
def inv(q):return q[:1]+tuple(-a for a in q[1:])
def mul(q,r):
 a,b,c,d=q; e,f,g,h=r
 return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e
def norm2(q):return sum(x*x for x in q)
def unit():
 v=[F(rng.randrange(-4,5),rng.randrange(1,5)) for _ in range(3)]; t=sum(a*a for a in v)
 return ((1-t)/(1+t),*(2*a/(1+t) for a in v))
def curvature(q):return scale(sub(q,inv(q)),F(1,2))
def ad(q,r):return mul(mul(q,r),inv(q))
def advance(y,s,n):
 Y=list(y); i,sign=s;Y[i]=(Y[i]+sign)%n;return tuple(Y)
def travel(U,y,word,n):
 P=ONE
 for s in word:
  z=advance(y,s,n); i,sign=s
  P=mul(P,U[y,i] if sign==1 else inv(U[z,i]));y=z
 return P,y
def canonical(i,j):return [(i,1),(j,1),(i,-1),(j,-1)]
counts=0
for n in (2,3,5):
 # shared compact links, not independently assigned plaquettes
 U={(y,i):unit() for y in product(range(n),repeat=4) for i in range(4)}
 for _ in range(50):
  y=tuple(rng.randrange(n) for _ in range(4))
  for i,j in product(range(4),repeat=2):
   if i==j:continue
   faces=[
    (canonical(i,j),[]),
    ([(j,1),(i,-1),(j,-1),(i,1)],[(i,-1)]),
    ([(i,-1),(j,-1),(i,1),(j,1)],[(i,-1),(j,-1)]),
    ([(j,-1),(i,1),(j,1),(i,-1)],[(j,-1)])]
   actual=(F(0),)*4; guide=(F(0),)*4
   for loop,w in faces:
    PL,Y=travel(U,y,loop,n);assert Y==y
    W,z=travel(U,y,w,n)
    p,q=min(i,j),max(i,j);sigma=1 if i<j else -1
    P,Y=travel(U,z,canonical(p,q),n);assert Y==z
    Psign=P if sigma==1 else inv(P)
    assert PL==ad(W,Psign)
    assert curvature(PL)==scale(ad(W,curvature(P)),sigma)
    actual=add(actual,scale(sub(PL,inv(PL)),F(1,8)))
    guide=add(guide,scale(ad(W,curvature(P)),F(sigma,4)))
    counts+=1
   assert actual==guide
# Alternate diagonal connector within the same square also works.
# An unrelated off-square loop generally changes the conjugacy.
U={(y,i):unit() for y in product(range(3),repeat=4) for i in range(4)}
y=(1,1,1,1);w,z=travel(U,y,[(1,-1),(0,-1)],3)
P,_=travel(U,z,canonical(0,1),3);PL,_=travel(U,y,[(0,-1),(1,-1),(0,1),(1,1)],3)
assert PL==ad(w,P)
X,_=travel(U,y,canonical(2,3),3)
assert PL!=ad(mul(X,w),P)

# Exact op-norm square comparison for unitary conjugations on SU2.
# Fundamental op norm of a quaternion matrix equals Euclidean q norm.
for _ in range(200):
 P,Q=unit(),unit();B=(F(0),*(F(rng.randrange(-5,6),7) for _ in range(3)))
 assert norm2(sub(ad(P,B),ad(Q,B)))<=4*norm2(sub(P,Q))*norm2(B)

# Even exterior bilinear split. Coefficients of j_other and jbar are distinct odd tags.
def eadd(*ps):
 d=defaultdict(F)
 for p in ps:
  for k,v in p.items():d[k]+=v
 return {k:v for k,v in d.items() if v}
def escale(p,t):return {k:t*v for k,v in p.items() if t*v}
def emul(p,q):
 d=defaultdict(F)
 for a,x in p.items():
  for b,y in q.items():
   if not a&b:
    s=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
    d[a|b]+=s*x*y
 return {k:v for k,v in d.items() if v}
def bil(x,G,y):return eadd(*(emul(x[i],emul(G[i][j],y[j])) for i in range(len(x)) for j in range(len(y))))
def exp(p):
 x=o={0:F(1)}
 for k in range(1,9):
  x=escale(emul(x,p),F(1,k));o=eadd(o,x)
 return o
for _ in range(100):
 n=4;G=[[{} for _ in range(n)] for _ in range(n)];Delta=[[{} for _ in range(n)] for _ in range(n)]
 for i,j in combinations(range(n),2):
  G[i][j]={0:F(rng.randrange(-3,4),5)};G[j][i]=escale(G[i][j],-1)
  Delta[i][j]={(1<<6)|(1<<7):F(rng.randrange(-3,4),5)};Delta[j][i]=escale(Delta[i][j],-1)
 jo=[{1<<i:F(rng.randrange(-3,4),5) for i in range(3)} for _ in range(n)]
 jb=[{1<<i:F(rng.randrange(-3,4),5) for i in range(3,6)} for _ in range(n)]
 j=[eadd(a,b) for a,b in zip(jo,jb)]
 ref=escale(bil(jb,G,jb),F(-1,2))
 residual=eadd(escale(bil(jo,G,jo),F(-1,2)),escale(bil(jo,G,jb),-1),escale(bil(j,Delta,j),F(-1,2)))
 full=escale(eadd(bil(j,G,j),bil(j,Delta,j)),F(-1,2))
 assert full==eadd(ref,residual)
 assert exp(full)==emul(exp(ref),exp(residual))
# Root triangle receipts, no unbounded-volume summation
for B in (100,121,999):
 for d in range(3):
  assert 32*B-d>30*B
 for R in (34*B,74*B):
  assert R+32*B<=500*B
print('PASS clover exact cyclic+orientation=',counts,'alternate connector positive=1, wrong off-square connector negative=1, transport=200, exterior contact/exponential=100, root margins=15')
