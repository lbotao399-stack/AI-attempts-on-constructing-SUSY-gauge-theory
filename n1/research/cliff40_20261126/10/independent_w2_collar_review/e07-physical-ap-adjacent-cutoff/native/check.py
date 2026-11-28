from fractions import Fraction as F
from itertools import product
import json

def ap(v,i):
 k,j=divmod(i,len(v))
 return (-1 if k%2 else 1)*v[j]
def D(a,v):
 return [(ap(v,j-1)-v[j])/(2*a)for j in range(len(v))]
def g(a,v):
 return [(ap(v,j+1)-v[j])/a for j in range(len(v))]
def avg(v):
 return [(x+y)/2 for x,y in zip(v[::2],v[1::2])]
def extend(eta):
 out=[]
 for i,x in enumerate(eta):
  out.extend([x,(x+ap(eta,i+1))/2])
 return out
def ip(a,w,x):return a*sum(u*v for u,v in zip(w,x))
def vals(a,eta,C):
 h=2*a; ef=extend(eta);C0=avg(C)
 return ip(a,ef,D(a,C)),ip(h,eta,D(h,C0)),ip(a/2,g(a,ef),C)
a=F(1,24);b=[]
V=[[F(i==j)for i in range(12)]for j in range(12)]
E=[[F(i==j)for i in range(6)]for j in range(6)]
for eta,C in product(E,V):
 x=vals(a,eta,C)
 assert x[0]==x[1]==x[2]
 b.append(x[0])
# Opposite within-block oscillation cancels for piecewise-linear coarse spectator.
# Merely restricting to retained-time points does not transport this real algebra.
eta=E[-1];C=[F(0)]*10+[F(1),F(-1)]
x=vals(a,eta,C)
bad=ip(2*a,eta,D(2*a,C[::2]))
assert x==(0,0,0) and bad==F(-1,2)
print(json.dumps(dict(status='EXACT_AP_TEMPORAL_TRANSPOSE_AND_AVERAGE_CONTROL',
 original_source_factors_not_replaced=True,algebraic_control_not_native_samples=True,
 tested_basis_pairs=len(b),nonzero_pairs=sum(x!=0 for x in b),
 antipodal_last_block_exact_average=str(x[0]),wrong_point_decimation=str(bad))))
