from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import argparse,json
from hashlib import sha256
p=argparse.ArgumentParser();p.add_argument('native_ward',type=Path);p.add_argument('bad_event',type=Path)
a=p.parse_args()
assert sha256(a.native_ward.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
bad=a.bad_event.read_bytes()
assert sha256(bad).hexdigest()=='8070ccffdf0379d4b2743c41e7f4237eabadad7fe7976913f7d2667728e9b582'
assert b'net**V*(Q/4)**E*10**11015<factorial(E)' in bad
T={((0,0,0),1),((0,0,1),2),((0,1,1),2),((1,0,0),1),((1,1,0),3),((1,1,1),3)}
X=list(product(range(6),repeat=4))
S={(x,d) for x in X if x[0] in (0,3) for d in (1,2,3) if (tuple(v%2 for v in x[1:]),d) in T}
assert len(S)==324 and sum(x[0]==0 for x,d in S)==162
def fwd(x,d):
 s=list(x);s[d]+=1
 q,t=divmod(s[0],6);s[0]=t;s[1]+=q
 return tuple(v%6 for v in s)
hits={e:0 for e in S}; marked=0
for x in X:
 for i,j in combinations(range(4),2):
  P={(x,i),(fwd(x,i),j),(fwd(x,j),i),(x,j)}
  y=P&S;assert len(y)<=1
  for e in y:hits[e]+=1
  if i and x[0] in (0,3):assert len(y)==1;marked+=1
assert set(hits.values())=={6} and marked==1296
# Exact arithmetic oracle for normalized independent signed raw lift integrals.
weights={0:F(1,5),1:F(-1,2),2:F(3,8),3:F(5,7)}
terms={(0,2):F(-2),(1,2):F(11,3),(0,3):F(5,4)}
def w(s):
 r=F(1)
 for i in range(4):r*=F(1,2)*(1+s[i]*weights[i])
 return r
br=sum(w(s)*sum(c*s[i]*s[j] for (i,j),c in terms.items()) for s in product([-1,1],repeat=4))
assert sum(w(s) for s in product([-1,1],repeat=4))==1
assert br==sum(c*weights[i]*weights[j] for (i,j),c in terms.items())
# Soft angular slabs and genuine same-law signed mass demonstration.
r=F(1,384)
assert F(7,11)**2*(1-r*r)>F(1,4)
assert 2*384**324<10**1000 and 10**11015>2*384**324
assert F(11,4)**9<10**4
assert 8*7776*2==124416 and 124416*4//9==55296
assert 7*7776==54432 and 1000+55296+54432+5060==115788
assert F(27,10)**64>2*10**27
h=F(1,2**30)
eps=F(1,10**27)
assert F(352)*eps/h**2+F(704)*(eps/h**2)**2<F(1,1000)
print(json.dumps(dict(all_marked_slices_spatial_plaquettes=marked,selected_odd_screw_native_center_signs=len(S),selected_each_source_slice=162,no_shared_Wilson_plaquette=True,width_max_one_link_incident_plaquettes=6,exact_soft_regular_Haar_lower='384^-324/2',true_signed_thermal_soft_regular_mass_lower='1e-115788',two_slice_source_attenuation_factor='1/64',strong_staple_residual_product_error_over_F_squared_lt='1e-3',global_midpoint_sign='UNKNOWN')))
