from pathlib import Path
from fractions import Fraction as Q
import json,sys
from collections import Counter
from hashlib import sha256
from itertools import combinations
from native48_pilot import R as R0
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
P=Path('native48_orbit_shell_hypergraph.json');D=json.loads(P.read_text())
C1={tuple(f['even']):f for f in D['C1_factors']}
V={tuple(o['site']) for o in D['odd_vertices'] if o['region']=='V928'}
col=lambda v:tuple(x%2 for x in v)+(sum(x//2 for x in v)%2,)
base={(1,0,1,1,0),(1,0,1,1,1),(0,1,0,0,0),(0,1,0,0,1)}
extra=(1,1,0,1,1)
S={v for v in V if col(v) in base|{extra}}
AD={v:set() for v in S}; FS=[]
for y,f in C1.items():
 x={tuple(o['site']) for o in f['odd'] if tuple(o['site']) in S}
 if x:
  FS.append((y,x))
  for v in x:AD[v].update(x-{v})
R=set(S);comp=[]
while R:
 x=min(R);R.remove(x);Q0=[x];T={x}
 while Q0:
  h=AD[Q0.pop()]&R;R-=h;Q0.extend(h);T|=h
 comp.append(sorted(T))
assert Counter(map(len,comp))=={1:96,20:8}
assert all(col(t[0])!=extra for t in comp if len(t)==1)
core21=[t for t in comp if len(t)==20]
def moment(a):return [sum(s*p**j for s,p in a) for j in range(3)]
def direct(v,y):
 e,d=edge(v,y);return qsign(e[:4],e[4],0,1),int(d*R0[0].get(e,0))
ns={};exec(Path('native48_orbit_shell_twocolor_nodes.py').read_text().split('with open("native48_orbit_shell_twocolor_nodes.txt"')[0],ns)
nn=int(sys.argv[1]) if len(sys.argv)>1 else 145;assert nn>=145
nodes=[]
for r in ns['cheb'](nn):
 w=tuple(Q(2,nn+1)*(1-z) for z in ns['sq'](r)[::-1]);nodes.append(ns['emit'](r)+' '+ns['emit'](w))
locations=[]
for number,V in enumerate(core21):
 ids={v:i for i,v in enumerate(V)};K=[(y,t) for y,t in FS if t&ids.keys()]
 assert all(t<=ids.keys() for _,t in K) and len(K)==74
 hold0=[int(col(v)==extra) for v in V];assert sum(hold0)==4
 g=[[] for _ in V];u=[[] for _ in V];pair={};tag=[];stars={};phase=[0]*20;marks=[]
 for j,v in enumerate(V):
  for y in sorted(set(neighbors(v))-C1.keys()):
   t=direct(v,y);g[j].append(t)
   if t[1]: marks.append((v,y,*t))
 assert sum(map(len,g))==66
 hubs={ids[v] for v in V if len(AD[v])>2}
 assert len(hubs)==4
 leaf=set()
 for y,t in K:
  if len(t)==3:
   ls={ids[v] for v in t if len(AD[v])==2}
   assert len(ls)==2;leaf|=ls
 C=set(range(20))-leaf;assert len(C)==8
 for y,t in K:
  a={ids[v] for v in t};w={};fixed=[]
  for o in C1[y]['odd']:
   v=tuple(o['site']);s=(o['sign'],o['phase'])
   if s[1]:marks.append((y,v,*s))
   if v in ids:w[ids[v]]=s
   else:fixed.append(s)
  assert a==set(w);h,d1,d2=moment(fixed)
  if len(a)==1:
   o=next(iter(a));b,q=w[o];u[o].append((h,d1,d2,b,q))
  elif len(a)==2:
   i,j=sorted(a); assert w[i]==w[j]==(1,0);pair[i,j]=h
   if d1 or d2:tag.append((y,i,j,d1,d2))
  else:
   z=next(v for v in a if v in C);ls=sorted(a-{z})
   assert all(w[v][0]==1 for v in a) and w[z]==(1,0) and d1==d2==0
   for v in ls:phase[v]=-w[v][1]
   stars[y]=(h,z,ls)
 assert len(pair)==8 and len(stars)==6 and len(tag)<=1
 E={i:sorted(set(j for a,b in pair for j in ([b] if a==i else [a] if b==i else []))) for i in C};assert all(len(a)==2 for a in E.values())
 tagd,tage=(tag[0][-2:] if tag else (0,0))
 order=[tag[0][2] if tag else min(C)]
 while len(order)<8:
  cand=set(E[order[-1]])-set(order)
  if len(order)==1 and tag:cand.remove(tag[0][1])
  order.append(min(cand))
 assert order[0] in E[order[-1]] and (not tag or order[-1]==tag[0][1])
 for old in (False,True):
  hold=hold0 if old else [0]*20
  # Verify there is no need to shift a fixed selected odd coordinate in this actual roster.
  assert not any(p and m for p,m in zip(phase,hold))
  G=[moment([(s,p-phase[v]) for s,p in gs]) for v,gs in enumerate(g)]
  U=[[ (h,d1-(q+phase[v])*h,d2-2*(q+phase[v])*d1+(q+phase[v])**2*h,b) for h,d1,d2,b,q in fs] for v,fs in enumerate(u)]
  with open(f'native48_orbit_shell_fifth_roster_n{nn}_c{number}_old{int(old)}.txt','w') as f:
   print(nn,file=f)
   print(*nodes,sep="\n",file=f)
   for a in range(20):
    print(*G[a],len(U[a]),*(v for b in U[a] for v in b),file=f)
   print(len(stars),file=f)
   for h,z,ls in stars.values():print(h,z,*ls,file=f)
   print(*order,file=f)
   print(*(pair[tuple(sorted((a,b)))] for a,b in zip(order,order[1:]+order[:1])),file=f)
   print(tagd,tage,file=f);print(*hold,file=f)
 locations.append(dict(component=number,sites=V,held_from_fifth=[v for v,h in zip(V,hold0) if h],n_marks=len(marks),all_marks=marks,tag=tag,
  rephase=phase,order=[V[x] for x in order],direct_moments=G,unary_moments=U,
  factor_centers=[x for x,_ in K],cycle_h=[pair[tuple(sorted((a,b)))] for a,b in zip(order,order[1:]+order[:1])]))
assert [l['n_marks'] for l in locations]==[0,0,3,19,1,0,0,0]
print(json.dumps(dict(hypergraph_sha256=sha256(P.read_bytes()).hexdigest(),selected=256,old=224,
  singleton_components=96,new_singleton_components=0,independent_fixed_conditioned_components=locations),indent=2))
