from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,contextlib,io
p=Path('ifa34-b130-remainder/check.py'); G={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()):exec(p.read_text().split('wa=')[0],G)
g=G['g']; p2=(5,3,8,3); F={}
for who in ('A','B','W'):
 F[who]={f:(set(V),m)for f,V,m in g['groups'][who]if p2 in V}
assert list(map(len,F.values()))==[3,1,4]
assert not any(m for J in F.values()for s,m in J.values())
bnext=(5,4,9,3)
bkey=('even',(5,3,9,3));wkey=('even',(4,3,8,3))
assert F['B']=={bkey:({p2,bnext},0)}
assert F['W'][wkey]==({p2},0)
Aback=[g['co'](bkey[1],q)for q in g['nb'](bkey[1]) if q not in {p2,bnext}]
Wback=[g['co'](wkey[1],q)for q in g['nb'](wkey[1]) if q!=p2]
assert Aback==[(1,0)]*6
assert sorted(Wback)==[(-1,0)]*2+[(1,0)]*5
assert g['co'](wkey[1],p2)==(1,0)
assert all(g['co'](*f[1])==(1,0)for f in F['W']if f[0]=='bond')
allprim=[]
for group,rows in F.items():
 for k,x in rows:
  if k=='bond':allprim.append((group,x))
  else:allprim.extend((group,tuple(sorted((x,y))))for y in g['nb'](x))
assert len(set(x for _,x in allprim))==len(allprim)==43
assert len([x for _,x in allprim if p2 in x])==8
centre=g['A'][p2];assert centre==(Q(-3,5),0,Q(4,5),0)
r=Q(1,320);eps=Q(4,5)*r+Q(3,10)*r*r
# Algebraic control validating projected kernels via finite real model (not source evidence).
# Ratios Z_x/Z have top derivative formulas in the proof, all log jets carry exact shared offsets.
print(json.dumps(dict(x=p2,three_owners={k:sorted(v)for k,v in F.items()},primitive_count=len(allprim),mark_owners_here=0,whole_law_original_source_tags='unchanged 15 marked primitive owners outside this attachment',B_coupling='F(k²||6e0+p2+q_B||²), q_B physical exterior (5,4,9,3)',W_coupling='exp(3k*u) F(k²(10+6u)); u=p2_0',W_negative_fixed_spokes=2,radial_center=str(centre[0]),radial_half_width_exact=str(eps),half_osc_log_R_upper=str(Q(15,4)*eps),half_osc_thermal_log_R_upper=str(Q(9,2)*eps),geometry_sha=sha256(p.read_bytes()).hexdigest()),indent=2))
