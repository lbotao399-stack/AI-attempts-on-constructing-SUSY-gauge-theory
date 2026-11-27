from fractions import Fraction as F
from itertools import product,combinations
from math import isqrt
import json
L=6;PTS=list(product(range(L),repeat=4))
I=(F(1),F(0),F(0),F(0));q=(F(3,5),F(0),F(0),F(4,5))
def mul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W
def inv(a):return a[0],-a[1],-a[2],-a[3]
def shift(x,m,d):
 y=list(x);y[m]=(y[m]+d)%L;return tuple(y)
def leaf(x,walk,field):
 r=I
 for d,s in walk:
  if s>0:r=mul(r,field.get((x,d),I));x=shift(x,d,1)
  else:x=shift(x,d,-1);r=mul(r,inv(field.get((x,d),I)))
 return r
planes=list(combinations(range(4),2))
def loop(i,j): return [(i,1),(j,1),(i,-1),(j,-1)]
def clover(x,Fld):
 R={}
 for i,j in planes:
  w=loop(i,j);h=[leaf(x,w[k:]+w[:k],Fld) for k in range(4)]
  R[i,j]=tuple(sum(a[d] for a in h)/2 for d in range(1,4))
 return R
a=(0,0,0,0);b=(2,0,0,0);mu=F(512)
out=[]
for s in (1,-1):
 Fld={((0,0,1,0),1):q, ((2,0,1,0),1):q if s>0 else inv(q)}
 S=sum(1-leaf(x,loop(i,j),Fld)[0] for x in PTS for i,j in planes)
 assert S==F(24,5)
 ca,cb=clover(a,Fld),clover(b,Fld)
 assert ca[1,2]==(0,0,-F(2,5)) and cb[1,2]==(0,0,-s*F(2,5))
 assert all(v==(0,0,0) for d,v in ca.items() if d!=(1,2))
 assert all(v==(0,0,0) for d,v in cb.items() if d!=(1,2))
 source_sq=4*sum(z*z for z in ca[1,2])
 sink_sq=4*sum(z*z for x in PTS if x[0]==2 for y in clover(x,Fld).values() for z in y)
 # Native Frobenius source and sink coefficient product upper.
 C=F(1)
 while C*C<source_sq*sink_sq:C+=1
 lead=s*F(8,25)
 mark_rem=64*C/(mu-4)
 assert mark_rem<abs(lead)
 out.append(dict(sink_inverse=(s<0),native_action=str(S),magnetic_source_sq=str(source_sq),
    full_time_slice_sink_sq=str(sink_sq),strict_C_upper=str(C),hopping_coefficient=str(lead),
    verified_finite_bare_mass=str(mu-4),error_scaled_by_mu3_upper=str(mark_rem),
    mark_and_oriented_raw_cofactor_sign=s))
print(json.dumps(dict(results=out,scope='fixed gauge fields, native origin0 and full spatial sink; not ensemble or near-zero mass'),indent=2))
