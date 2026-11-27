from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
exec(Path('native48_orbit_shell_sixth_sweep.py').read_text().split('base_components=')[0])
from native48_nonflat import qsign
old=json.load(open('native48_orbit_shell_sixth_41_geom_125.json'));J=json.load(open('native48_orbit_shell_sixth_41_next_cycles.json'))['minimal_two_insertions_true_cycles'][0]
B=[tuple(b) for b in old['actual_four_cut']];new={tuple(o) for o in J['add']}
X={tuple(q) for q,_ in old['true_tree_post']}-{tuple(old['reintroduced_even'])};T=X|new
H={y for q in T-set(B) for y in fin[q]}
G={};U={q:[] for q in T};E={};realAux=[]
mts={q:0 for q in T}
def co(a,b):
 e,d=edge(a,b);return qsign(e[:4],e[4],0,1),int(d*R0[0].get(e,0))
def mm(V):return [sum(s*p**j for s,p in V) for j in range(3)]
for q in T-set(B):
 x=[co(q,y) for y in sorted(set(neighbors(q))-C1.keys())]
 G[q]=mm(x);mts[q]+=sum(bool(k) for s,k in x)
for y in sorted(H):
 A=set(neighbors(y))&T
 if len(A)==1:
  q=next(iter(A));b,p=co(y,q);x=[co(y,z) for z in neighbors(y) if z!=q]
  U[q].append((*mm([(a,k-p) for a,k in x]),b));mts[q]+=int(p!=0)+sum(bool(k) for s,k in x)
 else:
  assert all(co(y,q)==(1,0) for q in A)
  x=[co(y,z) for z in set(neighbors(y))-A]
  assert not any(k for s,k in x)
  s=sum(s for s,k in x)
  if len(A)==2:E[tuple(sorted(A))]=(y,s)
  else:
   assert len(A)==3 and y==tuple(old['reintroduced_even']) and s==5
   realAux.append(y);T.add(y);G[y]=[5,0,0];U[y]=[];mts[y]=0
   for q in A:E[tuple(sorted([y,q]))]=(y,8)
assert len(realAux)==1
C=[]
for i,(k,*v) in enumerate(J['cycle']):
 v=tuple(v)
 if k=='q' or v in realAux:C.append(v)
 assert k in ('q','x')
assert len(C)==11
A={v:set() for v in T}
for b,c in E:A[b].add(c);A[c].add(b)
Y=set(C);assert all(len(A[v]&Y)==2 for v in C) and len(E)==len(T)
parent={};post=[];at={}
def visit(v,p,a):
 parent[v]=p;at[v]=a
 for w in sorted(A[v]-Y-{p}):visit(w,v,a)
 post.append(v)
for v in C:visit(v,None,v)
assert len(post)==len(T)
for leg in (1,2,3):
 v=B[leg];k=0
 while parent[v] is not None:
  p=parent[v];assert E[tuple(sorted((v,p)))][1]==6 and mts[v]==0
  k+=1;v=p
 assert k=={1:4,2:14,3:14}[leg] and mts[v]==0

mats=Counter()
for v,m in mts.items():mats[at[v]]+=m
assert sum(mts.values())==7 and len([x for x,v in mats.items() if v])==1 and all(mts[s]==0 for s in C)
markRoot=next(v for v in C if mats[v])
n=int(sys.argv[1]) if len(sys.argv)>1 else 125;assert n>=125
ns={};exec(Path('native48_orbit_shell_twocolor_nodes.py').read_text().split('with open("native48_orbit_shell_twocolor_nodes.txt"')[0],ns)
file=Path(f'native48_orbit_shell_sixth_4ax_input_{n}.txt')
with file.open('w') as f:
 print(n,len(T),len(C),file=f)
 for r in ns['cheb'](n):
  w=tuple(Q(2,n+1)*(1-z) for z in ns['sq'](r)[::-1]);print(ns['emit'](r),ns['emit'](w),file=f)
 for v in post:
  p=parent[v];idx=B.index(v) if v in B else -1
  print(post.index(p) if p else -1,idx,E[tuple(sorted((v,p)))][1] if p else 0,int(v in new),file=f)
  if idx<0: print(*G[v],len(U[v]),*(t for a in U[v] for t in a),file=f)
 i=C.index(markRoot);C=C[i+1:]+C[:i+1];assert C[-1]==markRoot
 print(*(post.index(v) for v in C),file=f)
 print(*(E[tuple(sorted((v,w)))][1] for v,w in zip(C,C[1:]+C[:1])),file=f)
 print(C.index(at[B[1]]),C.index(at[B[2]]),C.index(at[B[3]]),file=f)
deg=max(48+24*len(U[v])+sum(62 if E[tuple(sorted((v,w)))][1]==8 else 24 for w in A[v])+3 for v in T-set(B))
assert deg<=2*n-1
print(json.dumps(dict(true_C1=sorted(H),all_marks=sum(mts.values()),local_odd_released=len(T)-len(realAux)-4,only_marked_ring_site=markRoot,
 cycle_physical=J['cycle'],reexpanded_cyclic_vertices=C,reexpanded_edges=[(a,b,*w) for (a,b),w in sorted(E.items())],
 reintroduced=realAux,new=sorted(new),boundary=B,deg=deg,branch_offsets=sorted([v for v in G if v not in Y]),
 actual_axial_legs=B,actual_attachment_rows=[at[b] for b in B],outer_arm_lengths=[4,14,14],max_abs_direct_axis=max(abs(g[0]) for g in G.values()),uniform_factors=(len(H)-len(realAux))+(len(T)-len(B))+sum(t==8 for y,t in E.values()),source=sha256(file.read_bytes()).hexdigest()),indent=2))
