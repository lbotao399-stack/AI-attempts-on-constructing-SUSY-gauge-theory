#!/usr/bin/env python3
"""Exact Gaussian-rational truncated relative resolvent, shared heat moment and
Cauchy--Schwarz interpolation checks. Not an infinite-volume or spectral-gap test."""
from fractions import Fraction as F
from itertools import product
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm2(a):return a[0]**2+a[1]**2
one=(F(1),F(0)); zero=(F(0),F(0))
n=0; dates=0
for T in [0,1,2,3,7,13]:
 for z in [zero,one,(-F(1),F(0)),(F(3,5),F(4,5)),(F(-1,2),F(1,3))]:
  W=F(0); allowed=F(0)
  for q,o,p in [(F(1),F(-3,7),F(2,31)),(F(2,3),F(1),F(7,31)),(F(5,4),F(-2),F(11,31))]:
   h=(z[0]*q,z[1]*q); power=one; b=zero
   for _ in range(T):
    b=add(b,mul(power,(o,F(0))));power=mul(power,h)
   v=mul(add(one,(-h[0],-h[1])),b)
   residual=(o-v[0],-v[1])
   assert residual==mul(power,(o,F(0)))
   W+=p*norm2(residual);allowed+=p*o**2*q**(2*T);n+=1
  assert W<=allowed
for s,t in product(range(9),repeat=2):
 def mom(k):return sum(w*q**k for w,q in [(F(1,5),F(3,4)),(F(1,7),F(2)),(F(3,11),F(2,5))])
 assert mom(s+t)**2<=mom(2*s)*mom(2*t)
 dates+=1
print('PASS',n,'complex exact pair residuals;',dates,'weighted midpoint interpolation checks.')
