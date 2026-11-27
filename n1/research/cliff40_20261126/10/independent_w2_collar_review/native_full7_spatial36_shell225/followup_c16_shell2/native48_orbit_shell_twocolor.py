import json
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations
from hashlib import sha256
from native48_pilot import R
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
P=Path('native48_orbit_shell_hypergraph.json')
H=json.loads(P.read_text())
row=R[0]
sites={tuple(x['site']) for x in H['odd_vertices'] if x['region']=='V928'}
C1={tuple(x['even']) for x in H['C1_factors']}
def color(a):return tuple(x%2 for x in a)+(sum(x//2 for x in a)%2,)
C=((1,0,1,1,0),(1,0,1,1,1))
v={x for x in sites if color(x) in C}
assert Counter(color(x) for x in v)=={C[0]:64,C[1]:64}
A={x:set() for x in v};W=defaultdict(list)
for F in H['C1_factors']:
 vs=[tuple(o['site']) for o in F['odd'] if tuple(o['site']) in v]
 assert len(vs)<=2
 for x in vs:W[x].append(F)
 if len(vs)==2:A[vs[0]].add(vs[1]);A[vs[1]].add(vs[0])
assert max(map(len,A.values()))==1
block=set()
for x,ys in A.items():block.add(tuple(sorted([x,*ys],key=lambda z:C.index(color(z)))))
assert Counter(map(len,block))=={1:32,2:48}
recip={};RCP=[];Out=[];marks=set()
def E(y,o):
 e,d=edge(y,o);return e,qsign(e[:4],e[4],0,1),int(d*row.get(e,0))
for b in sorted(block):
 K=[]
 if len(b)==1:
  X=[None,None];X[C.index(color(b[0]))]=b[0]
 else:X=list(b)
 F={tuple(f['even']):f for x in b for f in W[x]}
 sig=[]
 for y,f in F.items():
  D=Counter();G=Counter();H0=[0,0,0];S=[]
  for o in f['odd']:
   z=tuple(o['site']);s=o['sign'];p=o['phase'];j=(X.index(z)+1) if z in X else 0
   H0[j]+=s;S.append((j,s,p))
   if p:
    e,sg,k=E(y,z);assert sg==s and k==p;marks.add(e)
  for (a,s,k),(d,t,p) in combinations(sorted(S),2):D[a,d]+=s*t*(p-k);G[a,d]+=s*t*(p-k)**2
  sig.append((*H0,D[0,1],D[0,2],D[1,2],G[0,0],G[0,1],G[0,2],G[1,2]))
 for x in X:
  l=[(s,k) for y in neighbors(x) if y not in C1 for (e,s,k) in [E(x,y)]] if x else []
  K.append((sum(s for s,k in l),sum(s*k for s,k in l),-sum(s*k*k for s,k in l)))
  if x:
   for y in neighbors(x):
    if y not in C1:
     e,s,k=E(x,y)
     if k:marks.add(e)
 k=(tuple(sorted(sig)),tuple(K),sum(1<<i for i,x in enumerate(X) if x))
 if k not in recip:recip[k]=len(RCP);RCP.append(k)
 Out.append(dict(sites=b,recipe=recip[k],allows=k[-1],actual_even_fields=sorted(F)))
count=Counter(z['recipe'] for z in Out)
with open('native48_orbit_shell_twocolor_input.txt','w') as f:
 print(len(RCP),file=f)
 for i,(G,K,m) in enumerate(RCP):
  print(i,count[i],m,len(G),file=f)
  for g in G:print(*g,file=f)
  for g in K:print(*g,file=f)
assert len(Out)==80
assert sum(Counter(len(b['sites']) for b in Out).values())==80
O={o for y in {((4+i)%16,(6-i)%16,j,3) for i in range(16) for j in (5,7)} for o in neighbors(y)}
def odd(e):
 a=e[:4];return a if sum(a)%2 else tuple((x+(i==e[4]))%16 for i,x in enumerate(a))
orig={e for e in row if odd(e) not in O}
assert len(orig)==79 and marks<=orig
print(json.dumps(dict(
 hypergraph_sha256=sha256(P.read_bytes()).hexdigest(),colors=C,per_color_vertices=64,
 components=Out,distinct_recipes=len(RCP),recip_counts=count,
 genuine_pairs=48,genuine_singletons=32,all_C1=1504,all_exterior_marks=79,
 responding_marks=sorted(marks),fixed_unused_marks=sorted(orig-marks),selected_factors=sum(len(x['actual_even_fields']) for x in Out),
 no_cross_component_factor=True,all_two_colors_selected_no_partial_subset=True),indent=2))
