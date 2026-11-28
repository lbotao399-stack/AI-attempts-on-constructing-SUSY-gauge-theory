from fractions import Fraction as F
from itertools import product,combinations
from hashlib import sha256
from pathlib import Path
import argparse,json
p=argparse.ArgumentParser();p.add_argument('witness',type=Path);p.add_argument('gauge',type=Path);a=p.parse_args()
def load(p,h):
 d=p.read_bytes();assert sha256(d).hexdigest()==h;return d
d=json.loads(load(a.witness,'ad18e443637345a7033e5f5ae472746c41efeae508aae1f49d87c915d1c520d3'))
load(a.gauge,'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')
assert d['original_screw_interval']==['-353/1620000','0']
N=6;Vs=216
C={(0,0,0),(0,3,0),(0,0,3),(0,3,3)}
cols={((t,*x),0) for t in range(N) for x in C}
assert len(cols)==24 and sum(p[0][0]==N-1 for p in cols)==4
def shift(c,i,a):
 x=list(c);x[i]+=a
 q,r=divmod(x[0],N);x[0]=r;x[1]+=q
 return tuple(y%N for y in x)
plaqs=[]
for s in product(range(N),repeat=4):
 for i,j in combinations(range(4),2):
  plaqs.append([(s,i),(shift(s,i,1),j),(shift(s,j,1),i),(s,j)])
assert max(len(set(p)&cols) for p in plaqs)==1
for p in cols:
 match=[pl for pl in plaqs if p in pl]
 assert len(match)==6
 ts={x[0] for pl in match for x,i in pl if i!=0}
 assert ts=={p[0][0],(p[0][0]+1)%N}
a=F(1,128);choice=F(1,8);rho=F(99,100)
assert F(1)-choice**2>rho*rho and (1-F(4,Vs))/8>F(35,100)**2
assert 2*choice**2<F(18,100)**2
assert (F(35,100)*rho-F(18,100))**2>a
eta=F(353,1620000);h=F(1,2**30);rad=h**4
d0=eta+8*h
assert a-d0-8*rad>F(1,140)
assert F(1,2)-d0>F(100,201)
eps=d0+(2+4*F(201,100))*F(4,Vs)
assert 2*eps<1
distortion=6*eps/(1-2*eps)
h1=(1-h*h)/(1+h*h);ell=2*h/(1+h*h);F0=4*h1*h1*ell*ell
outside=140*(128*rad/F0+1024*(rad/F0)**2)+4*140**2*8*rad
assert distortion+outside<F(9,5)
print(json.dumps(dict(mass_interval=['-353/1620000','0'],full_original_Haar_variables=len(cols),true_AP_seam_variables=4,max_free_temporal_links_per_actual_Wilson_plaquette=1,raw_W_gap_lower_before_spatial_pulse='1/128',actual_full_inverse_uniform_upper=140,Q_block_inverse_upper=2.01,effective_zero_momentum_shift_upper=float(eps),mark_distortion_over_F_squared=float(distortion+outside),true_conditional_negative_strict_lt=-.2,true_conditional_positive_strict_gt=.2,global_odd_midpoint='UNKNOWN')))
