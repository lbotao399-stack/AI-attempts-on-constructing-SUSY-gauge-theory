"""Exact rational spin-color quaternion completeness identity, not a link derivative bound."""
from fractions import Fraction as F
from random import Random
from itertools import product
r=Random(2057)
def q(*v):return tuple(F(x) for x in v)
z=q(0,0,0,0); units=[q(1,0,0,0),q(0,1,0,0),q(0,0,1,0),q(0,0,0,1)]
def mul(a,b):
 w,x,y,z=a;t,u,v,s=b
 return (w*t-x*u-y*v-z*s,w*u+x*t+y*s-z*v,w*v-x*s+y*t+z*u,w*s+x*v-y*u+z*t)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(c,a):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def eps(a,b,c):
 return 0 if len({a,b,c})!=3 else (1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1)
def sample():
 return [q(*(F(r.randrange(-5,6),r.randrange(1,5)) for _ in range(4))) for _ in range(3)]
def check(v,w):
 left=0
 for e,a in product(units,range(3)):
  h=z
  for b,c in product(range(3),repeat=2):
   h=add(h,scale(eps(a,b,c),mul(mul(conj(v[b]),e),w[c])))
  left+=dot(h,h)
 A=[[dot(x,y) for y in v] for x in v]; B=[[dot(x,y) for y in w] for x in w]
 right=4*(sum(A[i][i] for i in range(3))*sum(B[i][i] for i in range(3))-sum(A[i][j]*B[j][i] for i,j in product(range(3),repeat=2)))
 assert left==right
 return left
for i in range(100):check(sample(),sample())
for i in range(20):
 a,b=sample()[0],sample()[0]; c=[F(r.randrange(-3,4)) for _ in range(3)]
 assert check([scale(x,a) for x in c],[scale(x,b) for x in c])==0
print("PASS exact 120 quaternion spin-color identities, including 20 common rank-one color-line zero cases")
