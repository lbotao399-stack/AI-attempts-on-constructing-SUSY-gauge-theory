#!/usr/bin/env python3
"""Exact Gaussian-rational checks of the rank-one anomaly spectral mechanism.
Tests finite spin algebra/Gram orientation only, not the analytic continuum inputs.
"""
from fractions import Fraction as F
from itertools import product
import random
Z=(F(0),F(0));U=(F(1),F(0));ZERO=Z

def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[0],-a[1])
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cj(a):return(a[0],-a[1])
def abs2(a):return a[0]*a[0]+a[1]*a[1]
def scale(r,a):return(r*a[0],r*a[1])
def sm(xs):
 c=Z
 for x in xs:c=add(c,x)
 return c
def dot(a,b):return sm(mul(cj(x),y) for x,y in zip(a,b))
def outer(a,b):return [[mul(x,cj(y)) for y in b] for x in a]
def matadd(A,B):return [[add(a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
def mscale(a,A):return [[scale(a,x)for x in y]for y in A]
def mv(A,b):return [sm(mul(x,y)for x,y in zip(r,b))for r in A]
def det2(c,d):return add(mul(c[0],d[1]),neg(mul(c[1],d[0])))
def qrat(a,b):return (F(a),F(b))
e=[(Z,neg(U)),(U,Z)]  # epsilon columns +, -

def rankone():
 rng=random.Random(26122609);n=0
 for _ in range(2000):
  v=[qrat(rng.randint(-5,5),rng.randint(-5,5)) for _ in range(2)]
  if not any(x!=Z for x in v):continue
  P=outer(v,v);w=[neg(cj(v[1])),cj(v[0])];assert dot(w,v)==Z;n+=1
  for b,d in product(range(2),repeat=2):
   c=[mul(x,P[b][d])for x in e[b]]
   if P[b][d]!=Z:
    assert v[b]!=Z and det2(v,c)!=Z and dot(w,c)!=Z;n+=1
  assert any(det2(v,[mul(x,P[b][d])for x in e[b]])!=Z for b,d in product(range(2),repeat=2));n+=1
 return n

def nearcone():
 rng=random.Random(26122610);n=0
 # rational normalized spinors via stereographic real 3-sphere coordinates.
 for _ in range(2000):
  a,b,c=[F(rng.randint(-4,4),5)for _ in range(3)]
  r=a*a+b*b+c*c;den=1+r
  u=[((1-r)/den,2*a/den),(2*b/den,2*c/den)];v=[neg(cj(u[1])),cj(u[0])]
  assert sum(map(abs2,u))==sum(map(abs2,v))==1 and dot(u,v)==Z;n+=1
  lp=F(rng.randint(1,30),3);lm=lp*F(rng.randint(0,10),10)
  P=matadd(mscale(lp,outer(u,u)),mscale(lm,outer(v,v)))
  assert mv(P,u)==[scale(lp,z)for z in u] and mv(P,v)==[scale(lm,z)for z in v];n+=1
  value=F(0)
  for b,d in product(range(2),repeat=2):
   # exact contraction of the anomaly coefficient vector with the small eigenvector
   value+=abs2(dot(v,[mul(x,P[b][d])for x in e[b]]))
  assert value>=lp*lp/2;n+=1
  # Exact expression (the weaker lp^2/2 bound used in proof suffices).
  t=sum(abs2(z)**2 for z in u)
  assert value==lp*lp*t+lm*lm*(1-t);n+=1
 return n

if __name__=='__main__':
 a,b=rankone(),nearcone();print('PASS',a,'rank-one/orthogonal tests;',b,'near-cone Gram tests; total',a+b)
