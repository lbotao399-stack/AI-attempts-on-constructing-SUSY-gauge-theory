from pathlib import Path
import json
from collections import Counter,defaultdict
from itertools import combinations
from native48_pilot import R
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
G=json.load(open('native48_orbit_shell_hypergraph.json'))
V={tuple(x['site']) for x in G['odd_vertices'] if x['region']=='V928'}
color=lambda x:tuple(t%2 for t in x)+(sum(t//2 for t in x)%2,)
core={(1,0,1,1,0),(1,0,1,1,1),(0,1,0,0,0),(0,1,0,0,1)}
B={v for v in V if color(v) in core};assert len(B)==224
C1={tuple(y['even']) for y in G['C1_factors']}
A={v:set() for v in V};F=[];by=defaultdict(list)
for f in G['C1_factors']:
 p={tuple(q['site']) for q in f['odd'] if tuple(q['site']) in V}
 for v in p:A[v].update(p-{v});by[v].append(f)
 F.append((tuple(f['even']),p,sum(q['phase']!=0 for q in f['odd'])))
row=R[0]
def sp(p,q):
 e,d=edge(p,q)
 return qsign(e[:4],e[4],0,1),int(d*row.get(e,0)),e
candidates=[]
for w in V-B:
 n=A[w]&B
 q=n|set().union(*(A[v]&B for v in n))
 if len(q)!=2 or len(n)!=2 or any(A[v]&B for v in q):continue
 g=q|{w};maps=[(v,sorted(p&g),s) for v,p,s in F if p&g];couple=[z for z in maps if len(z[1])>1]
 if len(couple)!=2:continue
 src=sum(x[2] for x in maps)+sum(sp(v,x)[1]!=0 for v in g for x in neighbors(v) if x not in C1)
 candidates.append(dict(source_count=src,center=w,leaves=sorted(q),shared=couple,field_count=len(maps)))
assert len(candidates)==32
v=max(candidates,key=lambda a:(a['source_count'],a['center']))
p0,p1=v['leaves'];w=v['center'];pts=[p0,p1,w];assert v['source_count']>=4
models={x:sorted(set(tuple(o['even']) for o in by[x])) for x in pts}
choose=set().union(*(set(models[x]) for x in pts))
allreg={tuple(f['even']):f for f in G['C1_factors']}
buckets=[[] for _ in range(5)]
def nod(y,ix):
 F=allreg[y];U=[];Q=[0,0,0];D=Counter();G=Counter()
 for o in F['odd']:
  z=tuple(o['site']);r=ix.index(z)+1 if z in ix else 0
  a,b=o['sign'],o['phase'];Q[r]+=a;U.append((r,a,b))
 for (x,a,b),(y,c,d) in combinations(sorted(U),2):D[x,y]+=a*c*(d-b);G[x,y]+=a*c*(d-b)**2
 return (*Q,D[0,1],D[0,2],D[1,2],G[0,0],G[0,1],G[0,2],G[1,2])
for y in sorted(choose):
 e=set(pts)&set(neighbors(y))
 if len(e)==1:
  u=next(iter(e));buckets[pts.index(u)].append(nod(y,[u]))
 else:
  assert w in e and len(e)==2;a=next(iter(e-{w}));buckets[3+pts.index(a)].append(nod(y,[a,w]))
assert len(buckets[3])==len(buckets[4])==1
with open('native48_orbit_shell_threepath_input.txt','w') as f:
 for fs in buckets:
  print(len(fs),file=f)
  for x in fs:print(*x,file=f)
 for a in pts:
  ds=[sp(a,y) for y in neighbors(a) if y not in C1]
  print(sum(s for s,k,e in ds),sum(s*k for s,k,e in ds),-sum(s*k*k for s,k,e in ds),file=f)
cs=[]
for a in sorted({color(v) for v in V}-core):
 S={v for v in V if color(v) in core|{a}};Q=set(S);lens=[]
 while Q:
  x=Q.pop();p=[x];n=1
  while p:
   r=A[p.pop()]&Q;Q-=r;p.extend(r);n+=len(r)
  lens.append(n)
 cs.append(dict(color=a,vertices=len(S),largest=max(lens),component_hist=Counter(lens)))
assert min(q['largest'] for q in cs)==20
print(json.dumps(dict(selected=v,buckets=[len(s) for s in buckets],core_vertices=224,no_other_changed_components=True,
 response_marks_in_shared_factors=0,all_single_add_3path_candidates=candidates,one_complete_add_lower_bound_max_component=20,
 complete_add_scans=cs,true_transfer_path_not_independent=True),indent=2))
