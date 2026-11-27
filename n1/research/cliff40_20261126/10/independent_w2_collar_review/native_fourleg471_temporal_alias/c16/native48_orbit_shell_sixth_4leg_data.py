from pathlib import Path
from collections import deque
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
exec(Path('native48_orbit_shell_sixth_sweep.py').read_text().split('base_components=')[0])
from native48_nonflat import qsign
D=json.load(open('native48_orbit_shell_sixth_halves.json'))['half_cut'][1];W=set(map(tuple,D['right']))
base=json.load(open('native48_orbit_shell_sixth_tt_geom_111.json'));P=list(map(tuple,base['P']));T=set(P)
B=[P[0],P[-1]]
extra=[]
for v in sorted(tuple(x) for x in D['balanced_4_cut'] if tuple(x) not in T):
 Wn=next(tuple(a[2]) for a in D['cross'] if tuple(a[1])==v)
 todo=deque([[Wn]]);seen={Wn}
 while todo:
  p=todo.popleft()
  if p[-1] in P:break
  for z in sorted((go[p[-1]]&W)-seen):todo.append(p+[z]);seen.add(z)
 extra.append((v,p))
T|={q for v,p in extra for q in [v,*p]};B.extend(v for v,p in extra)
M=T-set(B)
assert len(M)==40 and sum(len(go[x]&T) for x in T)==86 and len(B)==4
G={};U={};E={};marks=0
def co(a,b):
 e,d=edge(a,b);return qsign(e[:4],e[4],0,1),int(d*R0[0].get(e,0))
def mm(V):return [sum(s*p**j for s,p in V) for j in range(3)]
for v in sorted(M):
 Q0=[co(v,y) for y in sorted(set(neighbors(v))-C1.keys())];G[v]=mm(Q0);marks+=sum(k!=0 for s,k in Q0);t=[]
 for y in sorted(fin[v]):
  A=set(neighbors(y))&T
  if len(A)>1:continue
  b,p=co(y,v);Q0=[co(y,z) for z in neighbors(y) if z!=v];marks+=int(p!=0)+sum(k!=0 for s,k in Q0)
  t.append((*mm([(s,k-p) for s,k in Q0]),b))
 U[v]=t
for a in sorted(T):
 for b in sorted(go[a]&T):
  if a>=b:continue
  X=fin[a]&fin[b];assert len(X)==1
  y=next(iter(X));t=[co(y,v) for v in neighbors(y)];assert all(p==0 for s,p in t) and co(y,a)[0]==co(y,b)[0]==1
  E[a,b]=(y,sum(s for s,p in t)-2)
HH={y for v in M for y in fin[v]};assert len(HH)==len(E)+sum(map(len,U.values()))
assert len(E)==43 and all(h in (2,6) for y,h in E.values())
parent={};post=[]
def route(v,p):
 parent[v]=p
 for w in sorted(go[v]&T):
  if w!=p:route(w,v)
 post.append(v)
route(B[0],None)
assert len(post)==44 and all(len(go[x]&T)==1 for x in B)
n=int(sys.argv[1]) if len(sys.argv)>1 else 111
assert n>=111
deg=[48+24*len(U[v])+24*len(go[v]&T)+3 for v in M]
assert max(deg)<=2*n-1
ns={};exec(Path('native48_orbit_shell_twocolor_nodes.py').read_text().split('with open("native48_orbit_shell_twocolor_nodes.txt"')[0],ns)
file=Path(f'native48_orbit_shell_sixth_4leg_input_{n}.txt')
with file.open('w') as f:
 print(n,len(T),file=f)
 for r in ns['cheb'](n):
  w=tuple(Q(2,n+1)*(1-z) for z in ns['sq'](r)[::-1]);print(ns['emit'](r),ns['emit'](w),file=f)
 for v in post:
  p=parent[v];idx=B.index(v) if v in B else -1
  print(post.index(p) if p else -1,idx,E[tuple(sorted((v,p)))][1] if p else 0,file=f)
  if idx<0:print(*G[v],len(U[v]),*(t for a in U[v] for t in a),file=f)
print(json.dumps(dict(actual_four_cut=B,ten_odd_previous_path=P,attached_real_corridors=extra,actual_C1=sorted(HH),literal_marks=marks,
 radial_n=n,degree=sorted(deg),true_tree_post=[(v,parent[v]) for v in post],edges=[(u,v,*p) for (u,v),p in E.items()],local_count=len(M),
 native_raw_edges=8*len(HH)+sum(len(set(neighbors(v))-C1.keys()) for v in M),
 max_direct_axis=max(g[0] for g in G.values()),source=sha256(file.read_bytes()).hexdigest()),indent=2))
