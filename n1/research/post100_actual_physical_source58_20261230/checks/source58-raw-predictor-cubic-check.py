"""Exact rational quaternion second-order jet identity and cubic action defect.
This is finite normalization algebra, not an independent minimizing-frame derivation.
"""
from fractions import Fraction as F
from itertools import product,combinations
def q(*a):return tuple(F(x) for x in a)
z=q(0,0,0,0);one=q(1,0,0,0)
I=q(0,1,0,0);J=q(0,0,1,0);K=q(0,0,0,-1)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(c,a):return tuple(c*x for x in a)
def mul(a,b):
 w,x,y,z=a;t,u,v,s=b
 return (w*t-x*u-y*v-z*s,w*u+x*t+y*s-z*v,w*v-x*s+y*t+z*u,w*s+x*v-y*u+z*t)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sumq(xs):
 o=z
 for a in xs:o=add(o,a)
 return o
def comm(a,b):return add(mul(a,b),scale(-1,mul(b,a)))
def n2(a):return dot(a,a)
def avg(xs):return scale(F(1,len(xs)),sumq(xs))
def expjet(x):return (one,x,scale(F(1,2),mul(x,x)))
def prod(a,b):return tuple(sumq(mul(a[j],b[k-j]) for j in range(k+1)) for k in range(3))
def productjet(xs):
 o=(one,z,z)
 for x in xs:o=prod(o,x)
 return o
FF={(0,1):I,(1,2):J,(2,0):K}
for (a,b),v in list(FF.items()):FF[b,a]=scale(-1,v)
def f(a,b):return FF.get((a,b),z)
L=3;ds=list(product([-1,0,1],repeat=4));variance=F(2,3)
def p(c,d,i):return sumq(scale(F(L,2)*c[k]+L*d[k],f(k,i)) for k in range(4))
for i,j in combinations(range(4),2):
 c=[0]*4;ci=c[:];ci[i]+=L;cj=c[:];cj[j]+=L
 jets=[]
 for d in ds:
  a=[p(c,d,i),p(ci,d,j),scale(-1,p(cj,d,i)),scale(-1,p(c,d,j))]
  jets.append([expjet(x) for x in a])
 M=[]
 for r in range(4):
  x=avg([row[r][1] for row in jets]);y=avg([row[r][2] for row in jets])
  # normalized E P: replace its radial second term by -|first mean|^2/2
  a=add(y,scale(-y[0]-F(1,2)*n2(x),one));M.append((one,x,a))
 M=productjet(M); C=[productjet(row) for row in jets]
 assert all(v[1]==scale(L*L,f(i,j)) for v in C)
 diff=add(M[2],scale(-1,avg([v[2] for v in C])))
 pred=scale(-L*L*variance,sumq(comm(f(k,i),f(k,j)) for k in range(4)))
 assert diff==pred
 action=2*dot(M[1],diff)
 predicted=-2*L**4*variance*sum(dot(f(i,j),comm(f(k,i),f(k,j))) for k in range(4))
 assert action==predicted
 if i==0 and j==1:assert action>0
print("PASS exact normalized-average vs coherent rectangle second jets and cubic chord-action signs on 6 orientations")
