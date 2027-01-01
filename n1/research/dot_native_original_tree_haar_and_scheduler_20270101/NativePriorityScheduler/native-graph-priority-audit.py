from pathlib import Path
import json,ast,heapq,collections,sys,hashlib
root=Path(__file__).resolve().parent.parent/'author-port';path=root/'target-graph.json';g=json.loads(path.read_text()); src=root/'project';objs=root/'objects'; logs=root/'logs'
base_head=(root/'target-build.log').open().readline();old_targets=ast.literal_eval(base_head.partition('targets ')[2]);
parent_pass={l.split()[-1] for f in root.glob('target-build*.log') for l in f.read_text(errors='replace').splitlines() if l.startswith('PASS ')}
# Snapshot only; parent currently active. Accept prior PASS with currently existing object/log and no source newer than object.
known=set()
for m in sorted(set(g)&parent_pass):
 p=Path(m.replace('.','/')+'.lean');o=objs/p.with_suffix('.olean');l=logs/(m+'.log')
 if o.exists() and l.exists() and o.stat().st_mtime>= (src/p).stat().st_mtime and b'error:' not in l.read_bytes():known.add(m)
sync_log=root.parent/'author-lane/parent-sync-dry-run-20270101-1533.log'
ready_sync={l.split()[1] for l in sync_log.read_text().splitlines() if l.startswith('READY ')} if sync_log.exists() else set()
# Only assume dry-run ready candidates copied in a hypothetical paused builder.
known2=known|ready_sync
r=collections.defaultdict(set)
for m,ds in g.items():
 for d in ds:r[d].add(m)
def closure(m):
 seen=set();todo=[m]
 while todo:
  x=todo.pop()
  if x in seen:continue
  seen.add(x);todo.extend(g[x])
 return seen
keys=['YM.CF.Vale.Archer','YM.CF.Vp929.Stage.API','YM.CF.Vp929.Budget.Correction','YM.CF.Vp929.Fixed.Delivery','Paper.Step13','Paper.Step08','Paper.Step09','Paper.Step10','Paper.Step12','Paper.Step24','YM.CF.Scree.Brief']
new_targets=keys+old_targets
memo={m:closure(m) for m in set(new_targets)}
print('graph',len(g),'sha',hashlib.sha256(path.read_bytes()).hexdigest(),'known parent',len(known),'dry-run exact candidates',len(ready_sync),'hypothetical synced',len(known2))

def stats(done):
 missing=set(g)-done; ready={m for m in missing if set(g[m])<=done}
 # Critical path length counts modules (unit cost), toward any goal within its missing closure.
 for key in keys:
  miss=memo[key]-done;dist={}
  def depth(m):
   if m not in miss:return 0
   if m not in dist:dist[m]=1+max((depth(d) for d in g[m]),default=0)
   return dist[m]
  cp=depth(key)
  print('goal',key,'missing',len(miss),'ready',len(miss&ready),'critical_path_units',cp)
 return missing,ready
missing,ready=stats(known2)

def simulate(done,targets,workers,heuristic):
 M=set(g)-done; prereq={m:len(set(g[m])&M) for m in M}; levels={m:i for i,m in enumerate(targets)}
 # Earliest priority whose exact closure contains candidate.
 p={m:next((i for i,t in enumerate(targets) if m in memo[t]),999) for m in M}
 # Longest downstream unit path to its assigned goal (same-priority region), plus immediate unlock among pending.
 dist={}
 def height(m):
  if m not in dist:dist[m]=1+max((height(x) for x in r[m] if x in M and p[x]==p[m]),default=0)
  return dist[m]
 def sortkey(m):
  if heuristic=='lex':return (p[m],0 if m=='Paper.Step01' else 1,m)
  return(p[m],-height(m),-sum(1 for x in r[m] if x in M and p[x]==p[m]),m)
 q=[(sortkey(m),m) for m in M if prereq[m]==0];heapq.heapify(q);finish={k:0 for k in keys if k in done};t=0;ct=0;first=[]
 while q:
  now=[]
  for _ in range(workers):
   if q:
    _,m=heapq.heappop(q);now.append(m)
  t+=1
  for m in now:
   ct+=1
   if len(first)<10:first.append(m)
   if m in keys:finish[m]=t
   for x in r[m]:
    if x in prereq:
     prereq[x]-=1
     if prereq[x]==0:heapq.heappush(q,(sortkey(x),x))
 print('schedule',heuristic,'workers',workers,'complete rounds',t,'modules',ct,'first',first)
 for k in keys:print(' finish',k,finish.get(k,'blocked'))
for workers in [2,3]:
 simulate(known2,old_targets,workers,'lex');simulate(known2,new_targets,workers,'lex');simulate(known2,new_targets,workers,'critical')
