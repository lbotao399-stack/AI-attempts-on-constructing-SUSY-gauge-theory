from pathlib import Path
import sys
sys.set_int_max_str_digits(0)
from fractions import Fraction as F
from itertools import product
from collections import deque
import json,math
# Import the prior exact checked geometry/radii, preserve its signed ratio receipt.
exec(Path('e07_marked_outer_haar.py').read_text().split('receipt=dict')[0])
# One-form pure center transformations: one sign per original periodic seam.
# Gauge-normalize back to fixed native exterior tree by vertex Z2 signs.
def mask(edge):
 x,a=edge
 return (1<<a) if x[a]==5 else 0
adj={x:[]for x in allsite}
for ed in T:
 x,a=ed; y=sh(x,a); k=mask(ed)
 adj[x].append((y,k));adj[y].append((x,k))
origin=(0,0,0,0); gbit={origin:0};queue=deque([origin])
while queue:
 x=queue.popleft()
 for y,k in adj[x]:
  if y not in gbit:gbit[y]=gbit[x]^k;queue.append(y)
assert len(gbit)==1296
def gmask(ed):
 x,a=ed
 return mask(ed)^gbit[x]^gbit[sh(x,a)]
assert all(gmask(z)==0 for z in T)
def bit(e,k):return (gmask(e)&k).bit_count()%2
patterns={tuple(bit(ed,k)for ed in sorted(Br-{e})) for k in range(16)}
assert len(patterns)==16
print('all 16 diagonal one-form center seams have distinct actual ordinary busy residual sign patterns')
# Every physical plaquette's center product is +1. Brand-new quiet flips do
# not enter direct source/active Wilson paths; exact quiet check inherited.
for x in allsite:
 for a in range(4):
  for b0 in range(a+1,4):
   s=gmask((x,a))^gmask((sh(x,a),b0))^gmask((sh(x,b0),a))^gmask((x,b0))
   assert s==0
assert not(Qr & set(map(conv,J['true_marked_plaquette'])))
for plaq in J['unmarked_wilson_plaquettes']:
 assert not(Qr & set(map(conv,plaq['physical_ordered_links'])))
# Exact free AP Pf^+: each spatial k, AP cos(theta0)=(+sqrt3/2,0,-sqrt3/2 repeated).
# The three products over time squared are algebraic-conjugate; no log numerical bound.
spcos=list(map(F,['1','1/2','-1/2','-1','-1/2','1/2']))
def anis(c):
 A0=4-sum(c); B0=A0*A0+1+sum(1-z*z for z in c)
 z=B0*(B0*B0-3*A0*A0)
 assert z>0
 return z**6
pf_free=math.prod(anis(c)for c in product(spcos,repeat=3))
# Same original frozen source Dirac changes only unit spatial directions 1/2:
# four hops of relative adjoint norm <=.02. Free inverse <=2 via AP temporal sin >=.5.
pf0_lower=pf_free*F('.84')**7776
# Hadamard per native row is sqrt(16+4)=sqrt20. Each of the +/- sign ranks 2
# projectors sums to I, row norm squares per spatial or temporal axis sum1.
Z_upper=20**3888
beta_ratio=pf0_lower/Z_upper
pre=next(k for k in range(1,3000)if beta_ratio>F(1,10**k))
print('exact free paired-mode Pf floor exponent, native frozen Pf/Z ratio exponent',len(str(pf_free.numerator))-len(str(pf_free.denominator)),pre)
# Exact Wilson inactive loss of the actual t2 anchor via fixed original graph.
from fractions import Fraction
p0=Path('e07_paired_inactive_geometry.py').read_text()
ns={'Path':Path}
exec(p0.split('S=[]')[0].replace("open('e07_nine_outer_open_patch.py').read()","Path('e07_nine_outer_open_patch.py').read_text()"),ns)
assert ns['A']==A
assert not (Qr & (ns['ld']|set(ns['marked'])))
exactW={ed for z,a,b0 in ns['inc'] for ed in ns['word'](z,ns['plane'](a,b0))}
assert Q==({(x,k)for x in allsite for k in range(4)}-A-ns['ld']-exactW)
IC=[]
for x in ns['L']:
 for a,b0 in ns['dirs']:
  word0=ns['plane'](a,b0)
  if not set(ns['word'](x,word0))&A:IC.append(ns['word_val'](x,word0,2)[0])
assert len(IC)==7722
loss=8*sum(1-z for z in IC)
# Inactive W total log perturb lower: at most 5 changed e loops at theta+transverse,
# all others at most 4R per loop. Use e^-a > 10^-a (e<10).
newloss=loss+40*(F('3e-5')+r)+8*7722*4*R
assert newloss>0
wl=-(-newloss.numerator//newloss.denominator)
print('original frozen inactive Wilson log loss',float(loss),'outward loss with actual all-link collar',float(newloss),'density log10 loss less than',wl)
# Bound physical bare uncut D below on same chart near center: original archived
# D_bare>=.0022, same even denominator window plus physical all-link pp/W drift.
theta_max=F('3e-5')
dt=theta_max**2*(gL*gL+gLL)/(2*(1-gL*theta_max))
Dlo=F('.0022')*(1-dt)*(1-slope)
assert Dlo>F('.00219')
assert F('.0023')**8*Dlo>F('1e-24') # native h48 > .0023
HaarExp=39+50*(len(Br)-1)+41*len(Qr)
mexp=HaarExp+pre+wl+24
print('16 mutually disjoint exact one-form images each full collar physical AP probability >10^-'+str(mexp))
print('native conditional ratio on every one-form image stays',float(n/d))
# Every residual quiet physical sign flip leaves the original conditional ratio
# identically unchanged pointwise; only inactive W* changes. The group orbit
# is 16*2^804 disconnected sign sectors in this certificate, not necessarily all
# disconnected in the true entire negative region.
assert -16*n/d>F('1e-11')
channels=len(Qr)+4
print('explicit disjoint sign-box components',f'2^{channels}')
print('strict negative whole constructed union signed magnitude >10^-'+str(mexp+11), '(16 physical symmetry copies only, ignore positive-mass quiet flips in magnitude floor)')
out=dict(quiet_center_bits=len(Qr),one_form_rank=4,explicit_disjoint_components=f'2^{channels}',signed_ratio_upper=str(n/d),mass_each_native_one_form_floor_exp=mexp,total_signed_magnitude_floor_exp=mexp+11,old_original_AP_mass_floor_exp=Pfloor,pf_Z_floor_exp=pre,inactive_W_floor_exp=wl)
Path('e07_marked_center_components.json').write_text(json.dumps(out,indent=2))
