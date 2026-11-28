from pathlib import Path
from hashlib import sha256
from collections import Counter
import json,sys
exec(Path('native48_orbit_shell_sixth_sweep.py').read_text().split('base_components=')[0])
from native48_nonflat import qsign
R0_path=Path('native48_orbit_shell_sixth_remainder_geom_125.json');RE=json.loads(R0_path.read_text())
L=Path('native48_orbit_shell_sixth_loop_geom_125.json');D=json.loads(L.read_text())
W=set(map(tuple,json.loads(Path('native48_orbit_shell_sixth_halves.json').read_text())['half_cut'][1]['right']))
X={tuple(a) for a,b,y,h in D['reexpanded_edges']}|{tuple(b) for a,b,y,h in D['reexpanded_edges']};X-={tuple(v) for v in D['reintroduced']};X|=set(map(tuple,RE['actual_independent_26_leftover']))
R=W-X;assert len(R)==21
Q={q for q in R if not(go[q]&X)}
mark=(3,6,5,5);neutral=Q-{mark};assert len(Q)==10 and len(components(neutral))==1
active={tuple(x) for x in D['true_C1']+RE['physical_new_C1']}
H=set().union(*(fin[v] for v in Q));HN=set().union(*(fin[v] for v in neutral))
assert len(H)==36 and len(HN)==33 and not(H&active)
assert not any(set(neighbors(q))&set(map(tuple,D['reintroduced'])) for q in Q)
assert not any(src[q] for q in Q)
HX={y for y in H if any(o['phase'] for o in C1[y]['odd'])}
assert len(HX)==1 and not HX&HN
Y=next(iter(HX));assert Y==(3,5,5,5)
remaining=R-Q
assert len(remaining)==11 and all(not src[q] for q in remaining)
assert all(not any(o['phase'] for o in C1[y]['odd']) for q in remaining for y in fin[q])
bridge=(2,7,4,4);ends=[(1,7,4,3),(3,7,4,5)]
assert bridge in remaining and ends[0] in X and ends[1] in neutral and go[bridge]&(X|Q)==set(ends)
bridge_fields=[]
for u in ends:
 y,=fin[bridge]&fin[u]
 assert all(o['phase']==0 and o['sign']==1 for o in C1[y]['odd'])
 bridge_fields.append(y)
assert len(fin[bridge]-set(bridge_fields))==2
def co(a,b):
 e,d=edge(a,b);return qsign(e[:4],e[4],0,1),int(d*R0[0].get(e,0))
def mm(V):return [sum(s*p**k for s,p in V) for k in range(3)]
contact=(3,7,4,5);fixed_unary=(2,7,4,5);assert contact in Q and fixed_unary in H
assert all(o["phase"]==0 and o["sign"]==1 for o in C1[fixed_unary]["odd"])
U={v:[] for v in Q};G={v:mm([co(v,w) for w in sorted(set(neighbors(v))-C1.keys())]) for v in Q}
E={};AUX=set();mcount=0;source_form=None
for y in sorted(H-{fixed_unary}):
 s=set(neighbors(y))&Q;l=len(s)
 if l==1:
  v=next(iter(s));b,p=co(y,v);x=[co(y,w) for w in set(neighbors(y))-{v}]
  t=(*mm([(a,k-p) for a,k in x]),b);U[v].append(t)
  mcount+=int(p!=0)+sum(int(k!=0) for _,k in x)
  if y==Y:source_form=t
 else:
  assert all(co(y,x)==(1,0) for x in s)
  k=mm([co(y,w) for w in set(neighbors(y))-s]);assert not k[1] and not k[2]
  if l==2:E[tuple(sorted(s))]=k[0]
  else:
   assert l==3 and k[0]==5;AUX.add(y);G[y]=k;U[y]=[]
   for x in s:E[tuple(sorted((x,y)))]=8
assert len(AUX)==2 and mcount==3 and len(E)==13
V=Q|AUX;gr={v:set() for v in V}
for a,b in E:gr[a].add(b);gr[b].add(a)
C=set(V);stem=[]
while True:
 z=sorted(v for v in C if len(gr[v]&C)==1)
 if not z:break
 for v in z:
  p=next(iter(gr[v]&C));stem.append((v,p));C.remove(v)
left,right=sorted(AUX);assert sorted(v for v in C if len(gr[v]&C)==3)==[left,right]
paths=[]
for v in sorted(gr[left]&C):
 p=[left,v]
 while p[-1]!=right:p.append(next(iter((gr[p[-1]]&C)-{p[-2]})))
 paths.append(p)
assert sorted(map(len,paths))==[3,5,5] and paths[0][2]==contact and paths[0][1]==mark
n=int(sys.argv[1]);S=Path(f'native48_orbit_shell_sixth_loop_input_{n}.txt');P=Path(f'native48_orbit_shell_sixth_detpayload_input_{n}.txt')
nodes=S.read_text().splitlines()[1:n+1];vs=sorted(V);I=lambda v:vs.index(v)
with P.open('w') as f:
 print(n,file=f);print(*nodes,sep='\n',file=f)
 for v in vs:print(*G[v],len(U[v]),*(x for u in U[v] for x in u),file=f)
 print(I(left),I(right),len(stem),I(contact),I(mark),file=f)
 for a,b in stem:
  h=E[tuple(sorted((a,b)))];assert h==6;print(I(a),I(b),h,file=f)
 for p in paths:
  print(len(p),*(I(v) for v in p),*(E[tuple(sorted((a,b))) ] for a,b in zip(p,p[1:])),file=f)
print(json.dumps(dict(old_right_69_no_shared_C1=True,remaining11_interface=sorted(remaining),unreleased_bridge=[bridge,ends,bridge_fields],neutral_connected_9=sorted(neutral),neutral_new_fields=sorted(HN),detached_10=sorted(Q),
 contact_odd=contact,removed_literal_fixed_unary=fixed_unary,source_hook_odd=mark,literal_marked_C1=Y,raw_marks=[(o['site'],o['sign'],o['phase']) for o in C1[Y]['odd'] if o['phase']],
 source_form=source_form,all36_new_C1=sorted(H),interior_aux=sorted(AUX),paths=paths,
 pair_edge_types=[[E[tuple(sorted((a,b)))] for a,b in zip(p,p[1:])] for p in paths],
 unmarked_stem=stem,local_terms=[(v,G[v],U[v]) for v in vs],globally_pin_even_e0_original=True,
 original69=sha256(R0_path.read_bytes()).hexdigest(),input=sha256(P.read_bytes()).hexdigest()),indent=2))
