from itertools import product,combinations
from pathlib import Path
import json, numpy as np
p=Path(__file__).resolve().parent
def sh(x,k):return tuple((u+(j==k))%6 for j,u in enumerate(x))
sites=list(product(range(6),repeat=4))
ss=[(0,0,0)]+[tuple(t%6 if a==j else 0 for a in range(3)) for j in range(3) for t in (-1,1)]
star={((1,)+v,0) for v in ss}
sv={x for a,k in star for x in (a,sh(a,k))}
pp=[{(x,a),(x,b),(sh(x,a),b),(sh(x,b),a)} for x in sites for a,b in combinations(range(4),2)]
bad=set.union(*(x for x in pp if x&star))
old_data=json.loads((p/'c15_forest_522_roles.json').read_text())
old,new=[{(tuple(x),a) for x,a in v} for v in old_data]; base=old|new
verts={x for a,k in base for x in (a,sh(a,k))}
universe={(x,a) for x in sites for a in (1,2,3) if x[a] in (1,4) and (x,a) not in bad and not {x,sh(x,a)}&sv}
moves=universe-base
moves={e for e in moves if not {e[0],sh(*e)}&verts}
print('unused disjoint eligible edges',len(moves),flush=True)
components={e:{e} for e in base}
nb={}
for face in pp:
 a=face&base
 if len(a)==2:
  v=next(iter(a&old));r=next(iter(a&new));components[r].add(v);nb[v]=r
for v,r in nb.items():components[v]=components[r]
ent={e:np.zeros(7) for e in base|moves}
for helper,w in [('verify_c15_star_projected_green.py',2),('verify_c15_star_projected_green0.py',1)]:
 s=(p/helper).read_text(); oldline='X=Y-(R.reshape(N*4,C*4)@np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1))).reshape(Y.shape)'
 s=s.replace(oldline,'X=Y-np.einsum("ik,kj->ij",R.reshape(N*4,C*4),np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1)),optimize=False).reshape(Y.shape)')
 s=s[:s.index('XR,XI=')]
 env={};exec(s,env)
 X=env['X'].copy();gm=env['gam'];I=env['I'];ix=env['ix']
 for t in range(14):
  c=slice(4*t,4*t+4);sg=1 if t<7 else -1
  X[:,:,c]=np.einsum('nsi,ij->nsj',X[:,:,c],(I-sg*gm[0])/2)
 for e in base|moves:
  k=e[1];x=e[0];y=sh(*e)
  a=np.einsum('ij,jk->ik',(I+gm[k])/2,X[ix[x]]) ;b=np.einsum('ij,jk->ik',(I-gm[k])/2,X[ix[y]])
  f=(np.abs(a)**2+np.abs(b)**2).sum(axis=0).reshape(14,4).sum(axis=1)
  ent[e]+=w*(f[:7]+f[7:])
links={v:set() for v in moves}
for face in pp:
 for v in face&moves:
  for e in face&base:links[v]|=components[e]
# Search low coupling cutset; deterministic cost, no sampling.
best=None
for use_abs in [0,.000001,.00001,.000025,.00005,.0001,.0003,.001]:
 for forbid in [False,True]:
  chosen=[];touch=set();avail=moves.copy()
  while avail and len(chosen)<26:
   rr=min(avail,key=lambda v:(sum(ent[e].sum() for e in links[v]-touch)+ent[v].sum()+use_abs*len(links[v]-touch),v))
   if len(chosen)>=18:
    data=[list(sorted(old-touch)),list(sorted(new-touch)),list(sorted(set(chosen)|touch))]
    score=sum(ent[e].sum() for e in data[2])
    # Optimize incremental support at >=18 added links.
    val=score+max(0,22-len(chosen))*.0001
    print('cutset estimate',len(chosen),len(data[2]),float(score),use_abs,forbid,flush=True)
    if best is None or val<best[0]:best=(val,data)
   chosen.append(rr);touch.update(links[rr])
   used={rr[0],sh(*rr)}
   avail={v for v in avail if not {v[0],sh(*v)}&used and (not forbid or not links[v]&links[rr])}
if best:
 (p/'candidate_roles.json').write_text(json.dumps(best[1],separators=(',',':')))
 print('best sizes',list(map(len,best[1])),best[0],flush=True)
