from fractions import Fraction as F
from itertools import product
import json
N=6
sites=set(product(range(N),repeat=4))
src=(0,0,0,0)
def nbr(x,ax,sgn):
    y=list(x); y[ax]=(y[ax]+sgn)%N
    return tuple(y)
def temporal_path_comps(E):
    U=set(E);lens={};wrap=0
    while U:
        x=U.pop(); comp=[x]
        for y in comp:
            for d in (1,-1):
                q=nbr(y,0,d)
                if q in U:U.remove(q);comp.append(q)
        lens[len(comp)]=lens.get(len(comp),0)+1
        if {x[0] for x in comp}>={0,N-1}:wrap+=1
    return lens,wrap
def check(I):
    E=sites-I
    port={x for x in I if any(nbr(x,k,d) in E for k in range(4) for d in (1,-1))}
    paths,wrap=temporal_path_comps(E)
    return dict(finest_active_spin_dim=12*len(I),exterior_spin_dim=12*len(E),
      port_spin_dim=12*len(port),port_sites_by_time={t:sum(p[0]==t for p in port) for t in range(N)},
      exterior_temporal_paths=paths,exterior_AP_wrap_paths=wrap,exterior_onsite_pin_orientation=(-1)**len(E),
      interior_onsite_pin_orientation=(-1)**len(I),parity_shuffle_sign=1)
A=check({x for x in sites if x[0] in (0,2,3,4)})
B=check({x for x in sites if x[0] in (2,3,4)}|{src})
assert A['exterior_temporal_paths']=={1:432} and A['exterior_AP_wrap_paths']==0
assert A['port_sites_by_time']=={0:216,1:0,2:216,3:0,4:216,5:0}
assert B['exterior_temporal_paths']=={1:2,3:215} and B['exterior_AP_wrap_paths']==215
assert B['port_sites_by_time']=={0:1,1:0,2:216,3:0,4:216,5:0}
assert A['exterior_onsite_pin_orientation']==1 and B['exterior_onsite_pin_orientation']==-1
assert A['interior_onsite_pin_orientation']==1 and B['interior_onsite_pin_orientation']==-1
print(json.dumps(dict(status='PASS',scope='exact original N6 graph only; no solve/sample/git',
  full_source_slice=A,point_source_refined=B,mass_exact=str(F(-1,5184)),
  full_exterior_lower_gap_exact=str(1-F(1,5184)),point_exterior_strict_rational_floor=str(F(1,4)-F(1,5184)),
  stage_weighted_conditional_moments='UNKNOWN'),indent=2))

