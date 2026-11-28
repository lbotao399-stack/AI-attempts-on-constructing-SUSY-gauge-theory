from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import combinations,product
import json
p='e07_kl_outer_radial_mass_target.py'; src=Path(p).read_text()
a={};exec(src[:src.index('# Reuse independently')],a)
mass_shift=a['eps']; base_ratio=a['start']; mass=a['m']
g='e07_kl_actual_outer_complement.py';s=Path(g).read_text()
# Reuse literal geometry and unconditional Q counts, but fix original b
# unshifted in the first stage; the enlarged genuine b is released last.
t={};exec(s[:s.index("ratio=F(shell['ratio_lower'])")],t)
q,b,c=(t[k]for k in ('q','b','c')); rb,Q1=t['B0'],t['Q1'];n=t['n']
assert b[0][0]==5 and b[1]==3 and q[1]==0 and q not in t['source']
G='e07_angle_num_ports.py'; sg=Path(G).read_text()
assert 'srcxx=[np.flatnonzero(ts==j) for j in (2,3)]' in sg
assert 'd=ff[z]-ff[t]' in sg and 'GG=(G0h[z]-G0h[t])' in sg
assert 'return -(yy0[0]-yy0[1])/2' in sg
uses=[]
for z in t['sites']:
 if z[0] not in (2,3,4):continue
 for i,j in combinations(range(4),2):
  x=t['plane'](i,j)
  for ell in range(4):
   w=t['word'](z,x[ell:]+x[:ell])
   assert w.count(b)<=1 and q not in w
   if b in w:uses.append((z,i,j,ell))
assert len(uses)==2 and all(z[0]==4 for z,*_ in uses)
# q,b incidence overlap exactly marked equivariant product and invariant.
wq={u for _,_,_,u in t['pla'] if q in u};wb={u for _,_,_,u in t['pla'] if b in u}
assert len(wb)==len(wq)==6 and len(wb&wq)==1
assert set(next(iter(wb&wq)))=={q,b,c,((5,0,0,1),0)}
I,J,C,S,h=(t[k] for k in ('I','J','C','S','h'))
J2=F(24)
db=20*rb
L0=7776*J*db/(1-J*db)+16*8*7776*rb
g0=2*C*I*S
da=2*(15000*rb*J*(S+100*rb)+C*I*J*db*(S+100*rb)+C*I*100*rb)
busy=h*(da+g0*L0)
stageA=(base_ratio-mass_shift-busy-t['Ns'])*(1-t['Ds'])
assert stageA>F('3e-12')
# Genuine independently free b in annulus about base I, simultaneously
# q(t)=w b(t)e c^-1. Both local links vary in true SU2 geodesic.
lo,hi=F('8e-10'),F('1.95e-9')
theta=hi/(1-hi*hi/4)
assert I/(1-I*(db+16*Q1+4*hi))<J2
# For fixed original other fields, true direct source only two clover
# leaves, b enters once; q absent. Both arms at two physical times and
# the actual half weight are covered by conservative factor 8 per leaf.
# Magnetic B0 is never read by b or q. Inverse Rank16 all signs retained.
s0=S+100*rb;c1=8*len(uses);c0=C+15000*rb+c1*hi
G0=2*s0*c0*J2
G1=2*s0*(c1*J2+c0*J2**2*4)
G2=2*s0*(c1*J2+2*c1*J2**2*4+c0*(2*J2**3*16+J2**2*8))
# Native growing two-link Dirac derivatives: norm 4theta,8theta².
# Trace rank <=16 for derivative/square; ten unmarked physical Wilson terms.
L1=8*J2*4+80
L2=8*(J2*8+(J2*4)**2)+80
E=1/(1-L1*theta)
eD=E*(L2+L1*L1)*theta**2/2
eN=h*E*(G2+2*L1*G1+(L2+L1*L1)*G0)*theta**2/2
# Odd antipodal angular directions cancel on raw N,D at common radius.
result=(stageA-eN)*(1-eD)
assert result>F('2e-12')
# Physical geometric Haar gain independent of e,w,p,r,k,l; exact beta/Pf
# density already transported. Compared to the previously shifted b-ball
# chord 1e-20, our new outer b annulus is completely disjoint.
assert lo>2*F('1e-19')+rb
vol=(hi**3*(1-hi**2/4)-lo**3)/rb**3
assert vol>F('6.8e33')
# Lower raw positive coeff before same exterior Haar; mass drift applied
# in precisely same relative homogeneous native Pf(m) convention.
v=json.loads(Path(a['shell']).read_text())
N0=F(v['positive_shell_mass'][0])
coeff=N0*(1-5*mass)*(1-L0)*(1-t['Ds'])*(stageA-eN)/base_ratio
assert coeff>F('2.8e-61')
# Prior t4-abs upper is unnecessary for proving normalization of a
# hard-cutoff complement: compare this admitted positive piece against
# earlier certificate negative upper, not purported entire complement.
orbit='e07_kl_center_orbit_collar.json'
o=json.loads(Path(orbit).read_text())
assert o['exact_D_and_N_multiplier']==16
assert F(o['polyakov_margin'])-6*hi>0
# Taking 16 copies of this disjoint region multiplies both raw positive and
# earlier negative by 16; its positivity remains proof of opposing sign
# beyond every member of the old center orbit, never of ambient total.
old='e07_kl_actual_outer_complement.json'
ancestor_lim=F(json.loads(Path(old).read_text())['original_union_abs_raw_N_upper_factor_per_Haar'])
# A coarser all-target old |N| ceiling was proved in all-target radial proof.
negative_hi=F('1e-51'); assert ancestor_lim<negative_hi
assert F(json.loads(Path('e07_kl_outer_radial_mass_target.json').read_text())['raw_neg_hi'])<negative_hi
assert coeff/negative_hi>F('1e-10')
qgain=(F(1000)*(1-Q1**2/4))**n
assert qgain>100**n
gain_exponent=2*n+23 # 7e33 geometric b gain times > 1e-10 raw coefficients
print('true source b leaves',uses)
print('target-stage ratio and physical quadratic b raw N/D drifts',float(stageA),float(eN),float(eD))
print('full angular actual source-coupled b annulus positive ratio',float(result),'raw coeff',float(coeff))
print('relative physical b-Haar gain >',float(vol),'net positive over old negative orbit >10^',gain_exponent)
deps=[p,g,G,a['shell'],orbit,old,'e07_kl_outer_radial_mass_target.json']
Path('e07_kl_b_source_annulus.json').write_text(json.dumps(dict(scope='actual noncentral source-coupled b annulus, t4, all target mass / original positive D, no ambient probability',
 b=b,q=q,b_leaf_occurrences=uses,b_chord=[str(lo),str(hi)],paired_neg_controls_unchanged=True,
 raw_coeff_lower=str(coeff),same_D_ratio_lower=str(result),raw_N_error_per_D=str(eN),raw_D_relative_error=str(eD),
 volume_gain_lo=str(vol),relative_decimal_gain=gain_exponent,input_sha256={k:sha256(Path(k).read_bytes()).hexdigest()for k in deps}),indent=2))
