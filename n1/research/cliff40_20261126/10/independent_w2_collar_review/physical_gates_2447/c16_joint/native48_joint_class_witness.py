from itertools import product,combinations
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
from native48_polymer import nb,edge,neighbors
from native48_nonflat import qsign
import json
r=json.loads(Path(__file__).with_name('native48_m4_signed_pair.json').read_text())
base=[(tuple(v),sg) for v,sg in r['exterior_signed_scalars']]
B0=tuple(sorted(map(tuple,[[5,4,5,4],[5,5,4,4]])))
x=(4,)*4
def tf(a,swap,mask):
 y=list(a)
 if swap:y[2],y[3]=y[3],y[2]
 for j in range(4):
  if mask>>j&1:y[j]=(8-y[j])%16
 return tuple(y)
states={}
for swap,mask,sg in product((0,1),range(16),(-1,1)):
 b=tuple(sorted(tf(v,swap,mask) for v in B0)); m=tuple(sorted((tf(v,swap,mask),sg*s) for v,s in base))
 assert tf(x,swap,mask)==x
 O={o for q in B0 for o in neighbors(q)}
 for o in O:
  for q in neighbors(o):
   e0=edge(o,q)[0]; ge=edge(tf(o,swap,mask),tf(q,swap,mask))[0]
   assert qsign(e0[:4],e0[4],0,1)==qsign(ge[:4],ge[4],0,1)
 assert sum(len(set(neighbors(q))&set(neighbors(x))) for q in b)==4
 states.setdefault((b,m),(swap,mask,sg))
items=list(states.items())
def comp(e,f):
 b,u=e[0];c,v=f[0]
 if b==c:return False
 ds=dict(v)
 return not any(p in ds and ds[p]!=s for p,s in u)
G=[0]*len(items)
for i,j in combinations(range(len(items)),2):
 if comp(items[i],items[j]):G[i]|=1<<j;G[j]|=1<<i
best=[];nodes=0
def exact(C,K):
 global best,nodes
 nodes+=1
 if len(K)>len(best):best=K
 while len(K)+C.bit_count()>len(best):
  l=C&-C;v=l.bit_length()-1;C^=l
  exact(C&G[v],K+[v])
exact((1<<len(items))-1,[])
all_b={u[0][0] for u in items}
conf=None
for a,b in combinations(items,2):
 if a[0][0]!=b[0][0] and not comp(a,b):
  M=dict(b[0][1]); p,s=next((p,s) for p,s in a[0][1] if p in M and M[p]!=s)
  conf=[a[1],b[1],a[0][0],b[0][0],p,s,M[p]];break
assert conf
common={}
for i in best:
 for z,s in items[i][0][1]:
  assert common.get(z,s)==s
  common[z]=s
w=Q(r['hamming_W1_strict_lower'])
print(json.dumps(dict(states=len(items),unique_blocks=len(all_b),joint_witness_max=len(best),clique_search_nodes=nodes,
 first_conflict=conf,chosen=[items[i][1] for i in best],common_pinned_exterior=sorted(common.items()),
 standalone_naive_sum_if_all_copies_realizable=str(len(all_b)*w),
 same_boundary_certified_cost_lower=str(len(best)*w),
 sum_of_actual_maxima_not_proven=True),indent=2))
