from pathlib import Path
from hashlib import sha256
from collections import deque,Counter
import json,sys
exec(Path('native48_orbit_shell_sixth_sweep.py').read_text().split('base_components=')[0])
A0=Path('native48_orbit_shell_sixth_loop_geom_125.json');D=json.loads(A0.read_text())
W=set(map(tuple,json.loads(Path('native48_orbit_shell_sixth_halves.json').read_text())['half_cut'][1]['right']))
C1s={tuple(v) for v in D['true_C1']};G={}
for a,b,y,h in D['reexpanded_edges']:
 a,b=tuple(a),tuple(b);G.setdefault(a,set()).add(b);G.setdefault(b,set()).add(a)
X=set(G)-set(map(tuple,D['reintroduced']))
Q0=next(c for c in components(W-X) if (0,11,4,4) in c)
assert len(Q0)==26 and not any(src[q] for q in Q0)
assert all(not(set(neighbors(q)) & set(map(tuple,D['reintroduced']))) for q in Q0)
E0=8*len(C1s)+sum(len(set(neighbors(v))-C1.keys()) for v in X-set(map(tuple,D['boundary'])))+121
assert E0==1689
plus={y for q in Q0 for y in fin[q]}-C1s
assert len(plus)==82 and all(not any(o['phase'] for o in C1[y]['odd']) for y in plus)
assert all(not any(o['phase'] for o in C1[y]['odd']) for q in Q0 for y in fin[q])
hit={v for q in Q0 for v in go[q]&X};assert len(hit)==6
R=set(map(tuple,D['reexpanded_cyclic_vertices']))
pipes=[];full=[]
for v in map(tuple,D['boundary'][2:]):
 t=deque([[v]]);S={v}
 while t:
  p=t.popleft()
  if p[-1] in R:break
  for v in sorted(G[p[-1]]-S):S.add(v);t.append(p+[v])
 p=list(reversed(p));j=next(i for i in range(1,len(p)) if p[i] in hit)
 assert j==6 and not any(go[q]&Q0 for q in p[:j])
 pipes.append(p[:j+1]);full.append(p)
dist=set(v for p in full for v in p[6:])
assert hit<=dist and not any(src[v] for v in dist)
assert all(not any(o['phase'] for o in C1[y]['odd']) for v in dist for y in fin[v])
H={frozenset(map(tuple,(a,b))):(tuple(y),h) for a,b,y,h in D['reexpanded_edges']}
from native48_nonflat import qsign
def co(a,b):
 e,s=edge(a,b);return qsign(e[:4],e[4],0,1),int(s*R0[0].get(e,0))
terms=[]
for p in pipes:
 F={H[frozenset((a,b))][0] for a,b in zip(p,p[1:])}
 assert all(H[frozenset((a,b))][1]==6 for a,b in zip(p,p[1:]))
 for v in p[1:-1]:
  s=[co(v,y) for y in set(neighbors(v))-C1.keys()];assert all(e==0 for a,e in s)
  t=[]
  for y in sorted(fin[v]-F):
   z=set(neighbors(y))&X;assert z=={v}
   b,p0=co(y,v);assert p0==0
   A=[co(y,q) for q in set(neighbors(y))-{v}];assert all(e==0 for a,e in A)
   t.append((sum(a for a,e in A),b))
  terms.append((sum(a for a,e in s),t))
assert len(terms)==10 and all(6+sum(len(terms[i][1])+1 for i in range(b,b+5))<=35 for b in (0,5))
for d,u in terms: assert 0<=d<=5 and all(b in (-1,1) for h,b in u)
n=int(sys.argv[1]) if len(sys.argv)>1 else 125
source=Path(f'native48_orbit_shell_sixth_loop_input_{n}.txt')
nodes=source.read_text().splitlines()[1:n+1]
Pout=Path(f'native48_orbit_shell_sixth_remainder_input_{n}.txt')
with Pout.open('w') as f:
 print(n,file=f);print(*nodes,sep='\n',file=f)
 for x,y in terms:print(x,len(y),*(z for V in y for z in V),file=f)
print(json.dumps(dict(source=sha256(A0.read_bytes()).hexdigest(),actual_independent_26_leftover=sorted(Q0),physical_new_C1=sorted(plus),old_centered_primitive_budget=E0,old_contact=sorted(hit),old_distal_actual=sorted(dist),
 clean_restricted_pipes=pipes,n= n,input=sha256(Pout.read_bytes()).hexdigest(),terms=terms,actual_prefixes_h6_no_sources=True),indent=2))
