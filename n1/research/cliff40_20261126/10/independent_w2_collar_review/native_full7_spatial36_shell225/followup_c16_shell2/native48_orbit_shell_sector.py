from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import json
from native48_pilot import R
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
raw=Path('native48_orbit_shell_hypergraph.json')
G=json.loads(raw.read_text())
V={tuple(x['site']) for x in G['odd_vertices'] if x['region']=='V928'}
E=defaultdict(set);vm=Counter()
C1={tuple(F['even']) for F in G['C1_factors']}
row=R[0]
def mark(o,y):
 e,d=edge(o,y)
 return qsign(e[:4],e[4],0,1),int(d*row.get(e,0)),e
def color(a):return tuple(x%2 for x in a)+(sum(x//2 for x in a)%2,)
for i,F in enumerate(G['C1_factors']):
 C=[tuple(o['site']) for o in F['odd'] if o['region']=='V928']
 assert len({color(a) for a in C})==len(C)
 M=sum(o['phase']!=0 for o in F['odd'])
 for a in C:E[a].add(i);vm[a]+=M
def direct(v):return [mark(v,y) for y in neighbors(v) if y not in C1]
W={v:vm[v]+sum(k!=0 for s,k,e in direct(v)) for v in V}
pair=list(map(tuple,G['release_pair']))
used=set().union(*(E[v] for v in pair))
selected=[]
for v in sorted(V,key=lambda v:(-W[v],len(E[v]),v)):
 if used&E[v]:continue
 used|=E[v];selected.append(v)
assert len(selected)==188 and len(used)==886 and all(E[v]&used for v in V)
assert all(not (E[x]&E[y]) for x,y in combinations(selected,2))
assert all(not (E[v]&(E[pair[0]]|E[pair[1]])) for v in selected)
ct=Counter(color(v) for v in V)
assert len(ct)==16
F=G['C1_factors']
def marks_sites(S):
 s=set()
 for i in set().union(*(E[v] for v in S)):
  y=tuple(F[i]['even'])
  for o in F[i]['odd']:
   a=tuple(o['site']);e,_=edge(y,a)
   if e in row:s.add(e)
 for v in S:
  for a,k,e in direct(v):
   if k:s.add(e)
 return s
pairmarks=marks_sites(pair)
with open('native48_orbit_shell_sector_input.txt','w') as out:
 print(len(selected),file=out)
 for i,v in enumerate(selected):
  print(i,len(E[v]),W[v],file=out)
  for j in sorted(E[v]):
   y=tuple(F[j]['even'])
   gs=[(int(tuple(o['site'])==v),o['sign'],o['phase']) for o in F[j]['odd']]
   a=[0,0];D=Counter();Q=Counter()
   for x,s,k in gs:a[x]+=s
   for (x,s,k),(w,t,p) in combinations(sorted(gs),2):
    D[x,w]+=s*t*(p-k);Q[x,w]+=s*t*(p-k)**2
   assert abs(a[1])==1
   print(*a,0,D[0,1],0,0,Q[0,0],Q[0,1],0,0,file=out)
  d=direct(v);print(sum(s for s,k,e in d),sum(s*k for s,k,e in d),-sum(s*k*k for s,k,e in d),file=out)
S=marks_sites(selected)
assert not S&pairmarks and (len(S),len(pairmarks))==(24,20)
# Full exterior roster: exclude original six odd-star sources entering the frozen two interior rings.
A={((4+i)%16,(6-i)%16,j,3) for i in range(16) for j in (5,7)}
O={x for q in A for x in neighbors(q)}
def odd(e):
 a=e[:4];return a if sum(a)%2 else tuple((x+(d==e[4]))%16 for d,x in enumerate(a))
fullE={e for e in row if odd(e) not in O}
assert len(fullE)==79 and (S|pairmarks)<=fullE
print(json.dumps(dict(graph_sha256=sha256(raw.read_bytes()).hexdigest(),exact_color_sizes={''.join(map(str,k)):v for k,v in ct.items()},
 selection_rule='pair pinned in selection, then greedily add high source count singleton only if disjoint from all prior C1 factor IDs',
 all_C1=1504,released_V=190,actual_pair=pair,native_singletons=[dict(site=v,field_ids=sorted(E[v]),actual_responding_mark_count=W[v]) for v in selected],
 maximal_not_optimal=True,response_factor_count=len(used),all_exterior_marks=79,
 responsive_pair_marks=sorted(pairmarks),responsive_singleton_marks=sorted(S),
 still_fixed_only_marks=sorted(fullE-S-pairmarks),no_double_count=True),indent=2))
