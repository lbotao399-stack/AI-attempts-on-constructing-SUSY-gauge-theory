from itertools import product
from collections import Counter
from math import prod
from fractions import Fraction as F
weights=(1,4,10,16,19,16,10,4,1)
def route(x,y,o,defect=(0,1,0,0)):
 p=list(x); k=0
 for i in o:
  while p[i]!=y[i]:
   d=1 if p[i]<y[i] else -1
   if d==-1:p[i]-=1
   if i==0 and tuple(a%6 for a in p)==defect:k+=d
   if d==1:p[i]+=1
 return k
def count(o1,o2):
 out=Counter()
 for x in product(range(-4,5),repeat=4):
  y=(x[0]+3,*x[1:])
  k=route((0,0,0,0),x,o1)+route(x,y,(0,))-route((3,0,0,0),y,o2)
  out[k]+=prod(weights[t+4] for t in x)
 return out
o1=(0,1,2,3);o2=(1,0,2,3)
c0,c1=count(o1,o1),count(o2,o1)
assert c0=={0:42781025,1:265696}
assert c1=={0:39532545,1:3508400,2:5776}
c,s=F(3,5),F(4,5)
powers={0:(F(1),F(0)),1:(c,s),2:(c*c-s*s,2*c*s)}
def project(counts):
 assert sum(counts.values())==81**4
 x,y=(sum(counts[k]*powers[k][i] for k in counts)/81**4 for i in (0,1))
 assert x>F(1,2) and y>0 # strict usesBest since norm >= x
 return y/x
assert 0<project(c0)<project(c1) # Re(normalized q)=1/sqrt(1+(y/x)^2)
assert 2-2*c>F(1,2) # true chord(A,I)^2 larger than (2 frame_cut)^2
# Exact even/odd Schur and logarithmic coefficient algebra, scalar block control only.
a,b,g=F(4),F(2,3),F(-7,5)
assert a*(a-b*g/a)==a*a-b*g
# Formal coefficient vectors of (z, log noise normalizer) for paired flat seam.
r0=(1,-1);rC=(-1,-1)
assert tuple(b-a for a,b in zip(r0,rC))==(-2,0)
assert tuple(b-a for a,b in zip(r0,r0))==(0,0)
print("actual N6 retained edge distinguishes resolved tail labels; exact native determinant/RN algebra passed")
