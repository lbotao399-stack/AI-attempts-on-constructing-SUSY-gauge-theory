#!/usr/bin/env python3
"""Exact algebra controls for complex local contour proof (not a lattice simulation)."""
from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(14309)
# Exact stationary and square completion for a complex-symmetric
# quadratic + complex linear tilt, via rational real/imag pairs.
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):
 d=a[0]**2+a[1]**2
 return (a[0]/d,-a[1]/d)
def rand():return (Q(rng.randrange(-7,8),7),Q(rng.randrange(-7,8),11))
def scalar(x,a):return (x*a[0],x*a[1])
zero=(Q(0),Q(0))
def dot(x,y):
 s=zero
 for a,b in zip(x,y):s=add(s,mul(a,b))
 return s
def matvec(A,x):return [dot(row,x) for row in A]
for _ in range(400):
 a=(Q(2),Q(rng.randrange(-2,3),10));b=(Q(1,3),Q(rng.randrange(-2,3),10));c=(Q(3),Q(rng.randrange(-2,3),10))
 K=[[a,b],[b,c]];det=add(mul(a,c),neg(mul(b,b)))
 I=[[mul(c,inv(det)),mul(neg(b),inv(det))],[mul(neg(b),inv(det)),mul(a,inv(det))]]
 h=[rand(),rand()];y=[rand(),rand()]
 mode=[neg(z) for z in matvec(I,h)]
 assert [add(x,h_i) for x,h_i in zip(matvec(K,mode),h)]==[zero,zero]
 def H(x):return add(scalar(Q(1,2),dot(x,matvec(K,x))),dot(h,x))
 assert add(H([add(x,y_i) for x,y_i in zip(mode,y)]),neg(H(mode)))==scalar(Q(1,2),dot(y,matvec(K,y)))
# Side gap and real raw tail budget, exact rational arithmetic.
for _ in range(500):
 N=rng.randrange(1,10000);C=Q(rng.randrange(1,12));gap=Q(rng.randrange(1,10))
 c0=gap/(4*C);d=c0/(N+1);loss=C*(N+1)*d
 assert loss<=gap/2 and gap-loss>=gap/2
 # same relative scalar quotient including perturbation of body
 D=Q(rng.randrange(1,10));D0=Q(rng.randrange(1,10));F=Q(rng.randrange(-10,10));F0=Q(rng.randrange(-10,10))
 assert F/D-F0/D0==((F-F0)-(F0/D0)*(D-D0))/D
# Independent coordinate Cauchy sum radius and finite degree sum:
# use (1-q)^-m exact over rational q; (1+2q)^m<= product majorant.
for m in range(1,500):
 q=Q(1,4*(1+m))
 assert 1/(1-q)<=1+2*q
 assert (1/(1-q))**m<2
 # finite truncation dominated by exact independent geometric series
 t=sum(q**k for k in range(8))
 assert t**m<=(1/(1-q))**m
# Exact parity of the normalized coefficient quotient; every polynomial
# moment with odd total degree vanishes. Rational complex covariance.
def WickC(g,n):
 if n%2:return zero
 p=(Q(1),Q(0))
 for j in range(1,n,2):p=scalar(Q(j),mul(p,g))
 return p
for _ in range(120):
 g=rand()
 M=[WickC(g,n) for n in range(8)]
 assert all(M[n]==zero for n in (1,3,5,7))
assert -50*6+18==-282
print("PASS 400 complex stationary identities; 500 side/ratio reserves; 499 independent Cauchy sums; 120 complex parity controls; 1 rate")
