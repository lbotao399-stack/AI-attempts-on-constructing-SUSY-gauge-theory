"""Exact rational unit-quaternion mixed-route and geometric-series checks.
Not a test of the actual generated history bank or its Fourier strip.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
r=Random(20270102)
def mul(a,b):
 w,x,y,z=a;t,p,q,v=b
 return (w*t-x*p-y*q-z*v,w*p+x*t+y*v-z*q,w*q-x*v+y*t+z*p,w*v+x*q-y*p+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def qmake(v):
 z=sum(t*t for t in v)
 return ((1-z)/(1+z),*(2*t/(1+z) for t in v))
def n2(v):return sum(x*x for x in v)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def adj(q):
 return [[mul(mul(q,tuple(F(int(k==i+1)) for k in range(4))),inv(q))[j+1]
          for i in range(3)] for j in range(3)]
def matrix_diff2(A,B):return sum((x-y)**2 for a,b in zip(A,B) for x,y in zip(a,b))
for _ in range(150):
 n=r.randrange(1,13); cap=F(1,5)
 A=[qmake([F(r.randrange(-3,4),5) for k in range(3)]) for j in range(n)]
 B=[mul(q,qmake([F(r.randrange(-1,2),20) for k in range(3)])) for q in A]
 assert max(n2(sub(a,b)) for a,b in zip(A,B))<=cap**2
 X=Y=(F(1),F(0),F(0),F(0))
 for a,b in zip(A,B):
    if r.randrange(2):a,b=inv(a),inv(b)
    X=mul(X,a);Y=mul(Y,b)
 assert n2(sub(X,Y))<=(n*cap)**2
 assert matrix_diff2(adj(X),adj(Y))<=3*(2*n*cap)**2
for _ in range(75):
 Q=[F(r.randrange(0,5),50) for i in range(4)];q=sum(Q)
 assert q<=F(1,2)
 for k in range(5):
  # Sum over actual power labels, not absolute of a signed matrix entry.
  assert sum((__import__('functools').reduce(lambda a,j:a*Q[j],I,F(1))
      for I in product(range(len(Q)),repeat=k)),F(0))==q**k
  # flat residual on each paired identity numerical label is exactly zero.
  assert sum((__import__('functools').reduce(lambda a,j:a*(Q[j]-Q[j]),I,F(1))
      for I in product(range(len(Q)),repeat=k)),F(0))==(1 if k==0 else 0)
assert max(82+6*12,14+18+5*12,2+7*12+6)<=180
print("PASS 150 mixed rational group routes, 375 actual power label sums, exponent ledger")
