from native48_shared_gauge import *
from pathlib import Path
q=json.loads(Path(__file__).with_name('native48_shared_gauge_pareto.json').read_text())
pt={tuple(x):tuple(p) for x,p in q['workload_pareto']['(1, 1)']['potential']}
a=M0.copy()
for x,p in pt.items():
 for e,sg in star(x).items():
  v=add(a.get(e,Z),p,sg)
  if v==Z:a.pop(e,None)
  else:a[e]=v
def cost(v):
 if v==Z:return 0
 return 7+2*bool(sum(w[j]*k*k for j,k in zip(ids,v)))+sum(bool(k)+(abs(k)>1) for k in v)
V={x for e in a for x in (e[:4],nb(e[:4],e[4],1))}
B={e for x in V for e in star(x) if e[:4] in V and nb(e[:4],e[4],1) in V}
moves=[]
while True:
 best=(0,)
 old={e:cost(v) for e,v in a.items()}
 for e in sorted(B):
  x=e[:4];y=nb(x,e[4],1);sx,sy=star(x),star(y)
  for j in range(len(ids)):
   for dx,dy in product((-1,1),repeat=2):
    nxt={}
    for g in sx.keys()|sy.keys():
     v=list(a.get(g,Z));v[j]+=sx.get(g,0)*dx+sy.get(g,0)*dy
     nxt[g]=tuple(v)
    delta=sum((v!=Z)-(g in a) for g,v in nxt.items())
    if len(a)+delta>324:continue
    gain=sum(old.get(g,0)-cost(v) for g,v in nxt.items())
    best=max(best,(gain,-delta,e,j,dx,dy,x,y,list(sorted(nxt.items()))))
 if best[0]<=0:break
 gain,_,e,j,dx,dy,x,y,nxt=best
 moves.append([gain,e,j,dx,dy])
 for g,v in nxt:
  if v==Z:a.pop(g,None)
  else:a[g]=v
 for x,d in [(x,dx),(y,dy)]:
  v=list(pt.get(x,Z));v[j]+=d;pt[x]=tuple(v)
assert vols(a)==C
print(json.dumps(dict(edges=len(a),incidences=sum(sum(bool(k) for k in v) for v in a.values()),
 arithmetic_proxy=sum(map(cost,a.values()))+60,mark_shifts=moves,potential=sorted(pt.items())),indent=2))
