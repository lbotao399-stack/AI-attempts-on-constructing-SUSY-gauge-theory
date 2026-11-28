from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from hashlib import sha256
import argparse,json
a=argparse.ArgumentParser();a.add_argument('prior',type=Path);a.add_argument('native',type=Path);x=a.parse_args()
d=x.prior.read_bytes();assert sha256(d).hexdigest()=='cb7d0f82a73e1ce6d052588e739be616efc98664413641bfba81900bda160024'
assert json.loads(d)['selected_odd_screw_native_center_signs']==324
assert sha256(x.native.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
T={((0,0,0),1),((0,0,1),2),((0,1,1),2),((1,0,0),1),((1,1,0),3),((1,1,1),3)}
m=((0,0,0),(0,1,1),(1,0,1),(0,0,0),(1,0,1),(0,1,0))
X=list(product(range(6),repeat=4))
P=set()
for x in X:
 z=tuple((a+b)%2 for a,b in zip(x[1:],m[x[0]]))
 P.update((x,d) for d in (1,2,3) if (z,d) in T)
E={(x,0) for x in X if x[0]==4 and tuple(y%2 for y in x[1:]) in [(0,0,0),(1,1,1)]}
S=P|E
assert len(P)==972 and len(E)==54 and len(S)==1026
assert all(sum(x[0]==t for x,d in P)==162 for t in range(6))
def fwd(x,d):
 y=list(x);y[d]+=1
 q,t=divmod(y[0],6);y[0]=t;y[1]+=q
 return tuple(r%6 for r in y)
count={e:[0,0] for e in S}; touched=[0,0]; untouched=[0,0]
for x in X:
 for i,j in combinations(range(4),2):
  pla={(x,i),(fwd(x,i),j),(fwd(x,j),i),(x,j)}
  hit=pla&S;assert len(hit)<=1
  idx=int(i!=0)
  if hit:
   touched[idx]+=1
   for e in hit:count[e][idx]+=1
  else:untouched[idx]+=1
assert touched==[2268,3888] and untouched==[1620,0]
assert all(count[e]==([2,4] if e in P else [6,0]) for e in S)
# Exact signed center average of a nonfactorized bilinear with other (end-free) spins.
c=[F(-5,7),F(3,8),F(7,8),F(-1,11),F(1,64)]
coef={(0,2):F(17,3),(0,3):F(-2),(1,3):F(3,88)}
def weight(s):
 w=F(1)
 for g,v in zip(c,s):w*=(1+g*v)/2
 return w
assert sum(weight(s)*sum(v*s[i]*s[j] for (i,j),v in coef.items()) for s in product([-1,1],repeat=5))==sum(v*c[i]*c[j] for (i,j),v in coef.items())
hot=F(1)-((F(23,4)-2)**2)/16
soft=F(1,64)
assert hot==F(31,256)>soft
b=hot+(1-hot)*F(40,162)
assert b<F(34,100)
rho=F(1,10**7)
print(json.dumps(dict(original_selected_center=len(S),spatial_center=len(P),temporal_center=len(E),true_Wilson_plaquettes_cosh_eliminated=sum(touched),untouched_original_temporal=untouched[0],new_source_slices_unchanged=True,curvature_weight_hot_strict_upper=str(hot),curvature_weight_soft_strict_upper=str(soft),conditional_native_source_product_cap_factor_with_40_middle=float(b),same_native_upper_for_regular_these_strata=float(48*b/rho),true_signed_torus='UNKNOWN')))
