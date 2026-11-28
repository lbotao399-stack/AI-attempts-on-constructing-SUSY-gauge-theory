from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
from collections import deque
import json
rd=lambda p:json.loads(Path(p).read_text())
sh=lambda s,d,k:tuple((a+(k if i==d else 0))%6 for i,a in enumerate(s))
sites=list(product(range(6),repeat=4))
plane=lambda a,b:((a,1),(b,1),(a,-1),(b,-1))
def word(z,steps):
 l=[]
 for a,d in steps:
  if d<0:z=sh(z,a,d)
  l.append((z,a))
  if d>0:z=sh(z,a,d)
 return tuple(l)
pdat='e07_outer_anisotropic_ports.json'; raw=rd(pdat)
dec=lambda x:(tuple(x[0]),x[1])
q,c,e,b=map(dec,raw['true_marked_plaquette'])
assert word(q[0],plane(0,3))==(q,c,e,b)
p=((2,0,0,0),3); r=((4,3,0,0),3); k=((0,2,3,2),3); l=((0,4,3,4),3)
active={q,e,p,r,k,l}
pla=[(z,a,b0,word(z,plane(a,b0)))for z in sites for a,b0 in combinations(range(4),2)]
source=set()
for z in sites:
 if z[0] in (2,3,4):
  for a,d in combinations(range(4),2):
   L=plane(a,d)
   for i in range(4):source.update(word(z,L[i:]+L[:i]))
 if z[0] in (2,3):source.add((z,0))
for a,d in combinations(range(1,4),2):
 P=plane(a,d)
 for i in range(4):source.update(word((0,0,0,0),P[i:]+P[:i]))
assert q not in source and e not in source
wal={e for *_,L in pla if set(L)&active for e in L}
resid=[dec(v)for v in raw['quiet_rooted_residual']]
js=[u for u in resid if u not in source|wal|active|{b,c}]
assert js
j=js[0]
assert sum(j in L for _,_,_,L in pla)==6
# Keep all genuinely dependent marked legs and the chosen spectator residual.
ban=active|{b,c,j}
start=(0,0,0,0); tree=[]; visited={start}; qq=deque([start])
while qq:
 s=qq.popleft()
 for a in range(4):
  for d in (-1,1):
   t=sh(s,a,d); E=(s if d>0 else t,a)
   if t not in visited and E not in ban:
    tree.append(E); visited.add(t); qq.append(t)
assert len(tree)==len(set(tree))==1295 and len(visited)==1296
outside=4*6**4-len(active)
residual=outside-len(tree)
assert outside==5178 and residual==3883
# Disjoint gauge-invariant signatures at remote t01 plaquettes, across all
# actual active variables, anchor t1...t6 time positions, not gauge labels.
sig_words=[word((i,3,3,3),plane(0,1))for i in range(6)]
assert not ({z for w in sig_words for z in w}&(active|{((5,0,0,0),1),j}))
sig=[tuple(t in ((i-1)%6,i) for t in range(6))for i in range(6)]
assert len(set(sig))==6
gfile='e07_kl_mass_quiet_directed_slope_gate.json'; G=rd(gfile)
assert F(G['target_mass_radius'])==F(1,41472)
f0,f1=map(F,G['individual_same_law_ratio_range'])
assert f1<0
# Actual coupled marked reconstruction q=w b e c^-1 gives ||dq||≤2rb
# for arbitrary independent b,c moves; e,w remain identical conditional variables.
rb=F('5e-21'); rq=F('1e-16')
# Physical original all active inverse from exact native compressed singular
# guard at every target mass, conservative 22 before both collar stages.
I=F(22); J=F(23)
dq=2*rq; db=20*rb # true eight-direction stenciling: six at rb, temporal q at 2rb
assert I*(dq+db)<1 and I/(1-I*(dq+db))<J
# Rank8 local quiet physical update, then fully independent busy collar.
quiet_log=4*I*dq/(1-I*dq)+48*rq
busy_log=7776*J*db/(1-J*db)+16*8*7776*rb # four letters max2rb; use factor16
L=quiet_log+busy_log
C=F(2200);S=F('.001');dC=15000*rb;dS=100*rb
raw0=2*C*I*S
raw_delta=2*(dC*J*(S+dS)+C*I*J*(dq+db)*(S+dS)+C*I*dS)
h=F('.0064407164864')
# Actual uncut normalized TV of density change given uniform |log r|≤L ≤L/2.
dz=h*(raw_delta+raw0*L)
assert dz<-f1
lo,hi=f0-dz,f1+dz
# Gauge-fixed residual collars positive. Conservative normalized Haar cap bound r^3/24.
# 3882 ordinary coordinates, one true independent quiet coordinate.
exp_h=(3*21+2)*3882+(3*16+2) # rb≥10^-21 and 24<100
# Distinct signature gaps quantitative using original stereo ±.005.
s=F(1,200); wv=(1-s*s)/(1+s*s);v=2*s/(1+s*s)
gap=1-(wv*wv-v*v)
assert gap>F('1e-4') and 8*rb<gap/3
print('actual selected dependent marked and independent quiet link',q,b,c,j)
print('true original collars radiation',float(rb),float(rq),'tree',len(tree),'all exc',residual,'norm dPWT',float(L),'obs drift',float(dz))
print('uniform true six-pane outside collar normalized sign',float(lo),float(hi),'one Haar residual mass >10^-',exp_h)
Path('e07_kl_mass_outer_collar.json').write_text(json.dumps(dict(scope='union of six disjoint gauge-invariant chart collars, exact original mass |m|<=1/41472, full e/p/r/k/l true W/H cap. No unselected exterior claim.',true_q_reconstruction='q=w b e inverse(c)',actual_q=q,marked_b=b,marked_c=c,quiet_spectator=j,full_residual_count=residual,tree_count=len(tree),nontree_ordinary_radius=str(rb),quiet_radius=str(rq),ruling_invariant_01_marker=[list(v)for v in sig],native_sign_interval=list(map(str,(lo,hi))),normalized_ratio_exterior_shift=str(dz),one_residual_geometric_Haar_lower_decimal_exponent=exp_h,parents={f:sha256(Path(f).read_bytes()).hexdigest()for f in [pdat,gfile]}),indent=2))
