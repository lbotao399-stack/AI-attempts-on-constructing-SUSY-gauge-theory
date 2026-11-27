from fractions import Fraction as F
from itertools import product
import json
N=36; eta=F(1,12*N**4)
q1=(F(3,5),F(),F(),F(4,5)); q3=(F(4,5),F(),F(),F(3,5))
o=(F(1),F(),F(),F()); r=(F(),F(),F(),F(1))
i=(F(),F(1),F(),F()); j=(F(),F(),F(1),F())
u=F(1,12000); S=2*u/(1+u*u); C=(1-u*u)/(1+u*u)
h=(C,F(),F(),S); assert C*C+S*S==1
def mul(a,b):
 a0,x,y,z=a; b0,l,m,n=b
 return (a0*b0-x*l-y*m-z*n,a0*l+b0*x+y*n-z*m,
   a0*m+b0*y+z*l-x*n,a0*n+b0*z+x*m-y*l)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def axis(g):return tuple(2*v for v in g[1:])
def link(x,d,qp):
 t=x[0]%N
 if d in (1,3) and t in (1,12,13):return q1 if d==1 else q3
 if d!=2:return o
 res=(o,r,(-F(1),F(),F(),F()),inv(r))[x[1]%4]
 if t==14:return mul(qp(x) if callable(qp) else qp,res)
 if t in (10,12,13,15):
  v=mul(res,h if x[1]%2==0 else inv(h))
  return tuple(-a for a in v) if t==15 else v
 return res
paths=lambda a,b:[
 [(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],
 [(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]
def hol(t,x1,seq,qp):
 x=[t,x1,0,0];g=o
 for d,s in seq:
  if s<0:x[d]-=1
  v=link(x,d,qp);g=mul(g,v if s>0 else inv(v))
  if s>0:x[d]+=1
 assert x==[t,x1,0,0]
 return g
def clov(t,x,a,b,qp):
 obs=[hol(t,x,p,qp) for p in paths(a,b)]
 return tuple(sum(g[j] for g in obs)/2 for j in (1,2,3))

v=F(1,130); c=(1-v*v)/(1+v*v); y=2*v/(1+v*v)
assert y<F(2,125)
def U(x):
 return ((y,c,F(),F()),(F(),F(),c,y),(-y,F(3,5)*c,F(4,5)*c,F()))[(x[1]+x[2]+x[3])%3]
def Uflip(x):return tuple(-a for a in U(x))
for x in (0,1,2,3,35):
 assert hol(13,x,paths(0,2)[0],U)[0] == -hol(14,x,paths(0,2)[0],U)[0]
 for t in (0,11,12,13):
  z=clov(t,x,0,2,U); w=clov(t,x,0,2,Uflip)
  s=tuple((a+b)/2 for a,b in zip(z,w))
  assert s==(F(),F(),S*(-1)**x if t==12 else F()),(x,t,s)
  assert clov(t,x,1,2,U)==(F(),F(),2-4*S*S if t in (12,13) else F(2))
assert hol(13,0,paths(0,2)[0],U)[1]!=0
print('native quaternion center symmetry, actual generic full-SU2 tube links, and retained source clover profile: PASS')
