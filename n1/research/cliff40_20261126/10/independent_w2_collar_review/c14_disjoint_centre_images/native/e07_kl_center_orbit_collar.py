from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
from collections import deque
import json
G='e07_kl_mass_outer_quiet_even_collar.py'
s=Path(G).read_text()
exec(s[:s.index("gfile='e07_kl_mass_quiet_directed")])
assert len(tree)==1295 and len(Q)==827 and residual==3883
srcanchor='e07_full_e_den_ports.py'
p=Path(srcanchor).read_text()
assert 'U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps);U[case,1]=A.quat(1,-eps)' in p
assert 'eps=F(1,200)' in p
dirs=[tuple(x) for x in product(range(6),repeat=4)]
xy=(3,3,3,3)
loops=[word(xy,((a,1),)*6) for a in range(4)]
defect=((5,0,0,0),1)
assert not (set().union(*map(set,loops)) & (active|{defect,b,c}))
rot=(1-F(1,200)**2)/(1+F(1,200)**2)
sv=2*F(1,200)/(1+F(1,200)**2)
zr=F(1); zv=F(0)
for i in range(6):zr,zv=zr*rot-zv*sv,zr*sv+zv*rot
assert zr>F('.998')
# All loops original real trace >.998: they are I or a single
# axis-fixed quaternion power (or its inverse for one case at t3).
for i in range(6):
 for a,lp in enumerate(loops):
  assert len(lp)==len(set(lp))==6
  assert all((t[0][0]==3 for t in lp)) if a else True
# Even over corresponding old quiet/busy collar and shifted pair, at
# worst all six loop letters move by 2e-10; b and active absent.
max_radius=F('2e-10')
assert zr-6*max_radius>F('.997')
centers=[]
aa=(0,0,0,0); ntd=0
adj={x:[]for x in dirs}
for (x,a) in tree:
 y=sh(x,a,1); adj[x].append((y,(x,a)));adj[y].append((x,(x,a)))
for tau in product((0,1),repeat=4):
 def ep(e):return tau[e[1]]*int(e[0][e[1]]==5)
 # Rooted gauge compensation; canonical tree stays in same gauge.
 phi={aa:0};dm=deque([aa])
 while dm:
  c0=dm.popleft()
  for y,E in adj[c0]:
   if y not in phi:phi[y]=phi[c0]^ep(E);dm.append(y)
 assert len(phi)==6**4
 def z(e):return ep(e)^phi[e[0]]^phi[sh(e[0],e[1],1)]
 assert all(z(e)==0 for e in tree)
 for _,_,_,L in pla:
  assert sum(z(e) for e in L)%2==0
  ntd+=1
 rsg=tuple(sum(z(e)for e in lp)%2 for lp in loops)
 assert rsg==tau and (any(z(e)for e in all_edges if e not in tree) == any(tau))
 centers.append(dict(twist=tau,loop_sign_parity=rsg,physical_negative_residual=sum(z(e)for e in all_edges)))
assert len(centers)==16 and ntd==16*7776
d0='e07_kl_mass_outer_quiet_even_collar.json'; dp='e07_kl_exact_shift_paired_radial_mass.json'; dl='e07_kl_l_outer_partition.json'
roots=[d0,dp,dl]
assert all(Path(f).exists()for f in roots)
scalar=[rd(d0)['native_same_D_target_ratio'][1],rd(dp)['native_same_Z_upper'],rd(dl)['directed']['comp_normalized_upper']]
assert all(F(v)<0 for v in scalar)
print('exact gauge-residual nontrivial sectors',len(centers),'plaquette parity tests',ntd,'remote Polyakov real margin',float(zr-6*max_radius))
print('original exact Pf/W gain',16,'unmatched-to-original fraction',15/16)
print('native same-Z upper inherited for full / moved pair / l physic complement',*[float(F(v))for v in scalar])
Path('e07_kl_center_orbit_collar.json').write_text(json.dumps(dict(
 scope='exact native SU2-center 1-form orbit extension of named exterior domains; not a full ambient probability or all exterior sign',
 Polyakov_root=xy,polyakov_margin=str(zr-6*max_radius),exact_D_and_N_multiplier=16,
 conditional_relative_outer_mass='15/16',sector_maps=centers, ratio_upper=scalar,
 pins={f:sha256(Path(f).read_bytes()).hexdigest()for f in [G,srcanchor,*roots]}),indent=2))
