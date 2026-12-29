from fractions import Fraction as F
from collections import defaultdict
from itertools import product
# polynomial odd degree two and ordinary even variables
class P:
 def __init__(self,d=None):self.d={} if d is None else {k:F(v) for k,v in d.items() if v}
 @staticmethod
 def odd(x):return P({((x,),()):1})
 @staticmethod
 def even(x):return P({((),(x,)):1})
 def __add__(self,o):
  if o==0:return self
  d=defaultdict(F,self.d)
  for k,v in o.d.items():d[k]+=v
  return P(d)
 __radd__=__add__
 def __neg__(self):return self*(-1)
 def __sub__(self,o):return self+(-o)
 def __mul__(self,o):
  if isinstance(o,(int,F)):return P({k:v*o for k,v in self.d.items()})
  d=defaultdict(F)
  for (a,b),x in self.d.items():
   for (c,e),y in o.d.items():
    z=a+c
    if len(set(z))!=len(z):continue
    sign=(-1)**sum(i>j for ii,i in enumerate(z) for j in z[ii+1:])
    d[tuple(sorted(z)),tuple(sorted(b+e))]+=x*y*sign
  return P(d)
 __rmul__=__mul__
 def __eq__(self,o):return isinstance(o,P) and self.d==o.d
def vec(s,odd=True):return [(P.odd if odd else P.even)(s+str(i)) for i in range(3)]
def add(a,b):return [x+y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def mul(a,c):return [x*c for x in a]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def eps(i,j,k):return 0 if len({i,j,k})<3 else (-1)**sum(x>y for x,y in [(i,j),(i,k),(j,k)])
def bracket(a,b):return [sum(eps(i,j,k)*a[j]*b[k] for j,k in product(range(3),repeat=2)) for i in range(3)]
def tri(a,b,c):return sum(eps(i,j,k)*a[i]*b[j]*c[k] for i,j,k in product(range(3),repeat=3))
x,y,u,z,v,a,b,c,d,B1,C1,D1=map(vec,['x','y','u','z','v','a','b','c','d','B1','C1','D1'])
g,g1,g2=map(lambda s:vec(s,False),['g','g1','g2'])
# Ω=g, Ω_1=g1, Ω_2=g2; sym b,c as in note
du2=sub(b,mul(bracket(g,x),F(2,3)));dz1=add(b,mul(bracket(g,x),F(1,3)))
dz2=sub(c,mul(bracket(g,y),F(1,3)));dv1=add(c,mul(bracket(g,y),F(2,3)))
da2=sub(sub(B1,mul(bracket(g1,x),F(2,3))),mul(bracket(g,u),F(5,3)))
db2=sub(sub(C1,mul(bracket(g,z),F(5,3))),mul(add(bracket(g2,x),bracket(g1,y)),F(1,3)))
dc2=sub(sub(D1,mul(bracket(g2,y),F(2,3))),mul(bracket(g,v),F(5,3)))
divW=dot(du2,c)+dot(u,dc2)-2*(dot(dz2,b)+dot(z,db2))+dot(d,a)+dot(v,da2)-dot(a,d)-dot(u,D1)+2*(dot(dz1,c)+dot(z,C1))-dot(dv1,b)-dot(v,B1)
R=dot(a,d)-3*dot(b,c)
PB=tri(x,v,g1)-tri(x,z,g2)-tri(y,z,g1)+tri(y,u,g2)
PC=tri(u,v,g)-tri(z,z,g)
target=-2*R+F(2,3)*PB+F(10,3)*PC
assert divW==target
print('PASS covariant R divergence correction',len(divW.d),'terms')
