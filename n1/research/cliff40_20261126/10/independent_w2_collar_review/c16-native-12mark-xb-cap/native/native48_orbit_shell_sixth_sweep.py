from pathlib import Path
from itertools import combinations,product
from collections import Counter,defaultdict
from hashlib import sha256
import json
from native48_pilot import R as R0
from native48_polymer import neighbors,edge
P=Path('native48_orbit_shell_hypergraph.json');D=json.loads(P.read_text())
C1={tuple(f['even']):f for f in D['C1_factors']}
V={tuple(o['site']) for o in D['odd_vertices'] if o['region']=='V928'}
src={v:[] for v in V};fin={v:set() for v in V}
for y,f in C1.items():
 for o in f['odd']:
  v=tuple(o['site'])
  if v in V:fin[v].add(y)
  if v in V and o['phase']:src[v].append((y,v,o['phase']))
for v in V:
 for y in set(neighbors(v))-C1.keys():
  e,p=edge(v,y);k=int(p*R0[0].get(e,0))
  if k:src[v].append((v,y,k))
col=lambda v:tuple(x%2 for x in v)+(sum(x//2 for x in v)%2,)
base={(1,0,1,1,0),(1,0,1,1,1),(0,1,0,0,0),(0,1,0,0,1),(1,1,0,1,1)}
Dcol={c:{v for v in V if col(v)==c} for c in set(map(col,V))}
S={v for v in V if col(v) in base}
go=defaultdict(set)
for y,f in C1.items():
 a={tuple(o['site']) for o in f['odd']} & V
 for v in a:go[v].update(a-{v})
def components(X):
 R=set(X);blocks=[]
 while R:
  v=min(R);R.remove(v);Q=[v];A={v}
  while Q:
   z=go[Q.pop()]&R;R-=z;A|=z;Q+=sorted(z)
  blocks.append(A)
 return blocks
def tagcount(X):
 H={y for x in X for y in fin[x]}
 return sum(o['phase']!=0 for y in H for o in C1[y]['odd'])+sum(a==v for v in X for a,b,k in src[v])
def width(X):
 G={v:go[v]&X for v in X};maxh=0;u=[];clq=0
 while G:
  v=min(G,key=lambda a:(sum(y not in G[x] for x,y in combinations(G[a],2)),len(G[a]),a))
  H=G.pop(v);maxh=max(maxh,len(H));u.append([v,sorted(H)])
  for x in H:G[x].discard(v);G[x]|=H-{x}
 # lower clique, hyperedge max first then exact search for at most 5
 GG={v:go[v]&X for v in X}
 def lower(a,B):
  nonlocal clq
  clq=max(clq,a)
  while len(B)+a>clq:
   z=B.pop();lower(a+1,GG[z]&B)
 lower(0,set(X))
 return maxh,clq-1,u
base_components=components(S); cid={v:i for i,b in enumerate(base_components) for v in b}
result=[];partial=[]
for c,N in sorted(Dcol.items()):
 if c in base:continue
 A=components(S|N);sizes=Counter(map(len,A));w={}
 for X in A:
  k=len(X)
  if X&N:
   hi,lo,_=width(X);w.setdefault(k,set()).add((lo,hi))
 for v in sorted(N):
  old={cid[q] for q in go[v]&S};X={v}|set().union(*(base_components[i] for i in old))
  lo,hi=0,0;hi,lo,order=width(X)
  oldmarks=tagcount(X-{v});m=tagcount(X)
  partial.append(dict(v=v,color=c,bases=sorted(map(lambda i: len(base_components[i]),old)),source_own=src[v],marks=m,prior_marks=oldmarks,lo=lo,hi=hi,size=len(X)))
 result.append(dict(color=c,added=len(N),component_hist=dict(sorted(sizes.items())),
  width_bounds_by_affected_size={k:sorted(v) for k,v in w.items()},
  source_marked_components=[dict(size=len(X),marks=tagcount(X),first=min(X)) for X in A if X&N and tagcount(X)]))
partial.sort(key=lambda v:(v['size'],-bool(v['source_own']),-v['marks'],v['v']))
print(json.dumps(dict(hypergraph=sha256(P.read_bytes()).hexdigest(),prior_blocks=Counter(map(len,base_components)),
 complete=result,partial_hist=Counter(p['size'] for p in partial),new_marked_partial_hist=Counter(p['size'] for p in partial if p['marks']),
 sorted_partial=partial),indent=2))
