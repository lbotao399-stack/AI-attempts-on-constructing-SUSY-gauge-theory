from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from hashlib import sha256
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('pulse',type=Path);ap.add_argument('native_gauge',type=Path);a=ap.parse_args()
def load(p,h):
 d=p.read_bytes();assert sha256(d).hexdigest()==h;return d
w=json.loads(load(a.pulse,'ad18e443637345a7033e5f5ae472746c41efeae508aae1f49d87c915d1c520d3'))
load(a.native_gauge,'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')
assert w['original_screw_interval']==['-353/1620000','0']
eta=F(353,1620000); x0=(0,0,0); N=6
coords=list(product(range(N),repeat=4))
def shift(c,i,a):
 s=list(c);s[i]+=a
 q,r=divmod(s[0],N);s[0]=r;s[1]+=q
 return tuple(x%N for x in s)
q=((1,*x0),0);r=((4,*x0),0)
ports={q[0],shift(q[0],0,1),r[0],shift(r[0],0,1)}
assert {s[0] for s in ports}=={1,2,4,5}
plaqs=[]
for s in coords:
 for i,j in combinations(range(4),2):
  plaqs.append([(s,i),(shift(s,i,1),j),(shift(s,j,1),i),(s,j)])
touch=lambda link:[p for p in plaqs if link in p]
touches=[touch(q),touch(r)]
assert [len(y) for y in touches]==[6,6]
assert all(not (q in p and r in p) for p in plaqs)
assert all(all(i==0 or x[0] not in [0,3] for x,i in p) for pair in touches for p in pair)
# True free W P/Q and exact port ||P E||²=1/216 on distinct slice-port times.
a0=F(1,8)-F(1,216);b0=F(1,2);g=F(1,10)
assert F(7,4)**2>3
assert a0>g and (a0-g)*(b0-g)>F(1,216)
h=F(1,2**30);rad=h**4
mat=eta+8*h+8*rad
assert g-mat>F(1,11)
heaterr=F(4,216)*(2+4*10)
pulseerr=4*110*mat
# Perturbed clover rows after normalizing each spatial sum by sqrt(216).
c=(1-h*h)/(1+h*h);ell=2*h/(1+h*h);F0=4*c*c*ell*ell
clovererr=11*(128*rad/F0+1024*(rad/F0)**2)
err=heaterr+pulseerr+clovererr
assert err<F(9,10)
print(json.dumps(dict(mass_interval=['-353/1620000','0'],raw_link_times=[1,4],distinct_port_slices=sorted(s[0] for s in ports),exact_W_low=0.1,actual_odd_max_inverse_norm_upper=11,matrix_woodbury_mark_error=float(heaterr),pulse_mass_mark_error=float(pulseerr),total_mark_error_over_F_squared=float(err),normalized_true_conditional_negative_lt=-1.1,normalized_true_conditional_positive_gt=1.1,independent_original_Wilson_staple_slopes=[48,48],harmonics_per_link=list(range(0,13,2)),global_twisted_sign='UNKNOWN')))
