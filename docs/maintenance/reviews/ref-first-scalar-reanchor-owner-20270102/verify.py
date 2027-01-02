from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(81)
def mul(a,b):
 a0,a1,a2,a3=a;b0,b1,b2,b3=b
 return (a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def ad(a,b):return mul(mul(a,b),inv(a))
def dot(a,b):return sum(x*y for x,y in zip(a[1:],b[1:]))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def ns(a):return sum(x*x for x in a)
def randU():
 x=[Q(rng.randrange(-3,4),5)for _ in range(3)];z=sum(v*v for v in x)
 return ((1-z)/(1+z),*(2*v/(1+z)for v in x))
def randF():return (Q(0),*(Q(rng.randrange(-5,6),7)for _ in range(3)))
n=0
for _ in range(200):
 u,v,c=randU(),randU(),randU()
 a,b=randF(),randF()
 path=mul(inv(u),v)
 A=dot(ad(u,a),ad(v,b));B=dot(a,ad(c,b))
 assert A==dot(a,ad(path,b))
 assert (A-B)**2<=4*ns(a)*ns(b)*ns(sub(path,c))
 for aa,bb in product((0,1),repeat=2):
  assert aa*A-bb*B==aa*bb*(A-B)+aa*(1-bb)*A-(1-aa)*bb*B
  n+=1
print("PASS",n,"exact SU2 reanchor, L2 adjoint chord, and mask attachment checks")
