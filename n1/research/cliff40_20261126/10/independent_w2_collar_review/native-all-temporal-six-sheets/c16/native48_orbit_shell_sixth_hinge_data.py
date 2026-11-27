from pathlib import Path
from hashlib import sha256
import json,sys
from collections import Counter
exec(Path('native48_orbit_shell_sixth_sweep.py').read_text().split('base_components=')[0])
D=json.loads(Path('native48_orbit_shell_sixth_detached_geom_125.json').read_text())
q,ends,bridge=D['unreleased_bridge'];q=tuple(q);ends=list(map(tuple,ends));bridge=set(map(tuple,bridge));assert len(bridge)==2
fields=fin[q]-bridge;assert len(fields)==2 and not src[q]
marked=tuple(D['source_hook_odd']);assert D['source_form']==[7,1,3,1]
src_link,=fin[marked]&fin[ends[1]]
assert all(o['phase']==0 and o['sign']==1 for o in C1[src_link]['odd'])
from native48_nonflat import qsign
def co(a,b):
 e,d=edge(a,b);return qsign(e[:4],e[4],0,1),int(d*R0[0].get(e,0))
z=[co(q,y) for y in set(neighbors(q))-C1.keys()]
assert all(not t for s,t in z)
u=[]
for y in sorted(fields):
 b,z0=co(y,q);x=[co(y,v) for v in set(neighbors(y))-{q}]
 assert z0==0 and all(t==0 for s,t in x)
 u.append((sum(s for s,t in x),b))
h=sum(s for s,t in z);assert abs(h)<=5
p=Path(f'native48_orbit_shell_sixth_loop_input_{sys.argv[1]}.txt');n=int(sys.argv[1])
pts=p.read_text().splitlines()[1:n+1]
o=Path(f'native48_orbit_shell_sixth_hinge_input_{n}.txt')
with o.open('w') as f:print(n,file=f);print(*pts,sep='\n',file=f);print(h,len(u),*(v for t in u for v in t),file=f)
print(json.dumps(dict(hinge=q,near_endpoint=ends[0],detached_endpoint=ends[1],pair_fields=sorted(bridge),private=sorted(fields),actual_detached_source_link=src_link,actual_detached_marked_odd=marked,direct_h=h,private_moments=u,
prior_detached=sha256(Path('native48_orbit_shell_sixth_detached_geom_125.json').read_bytes()).hexdigest(),input=sha256(o.read_bytes()).hexdigest()),indent=2))
