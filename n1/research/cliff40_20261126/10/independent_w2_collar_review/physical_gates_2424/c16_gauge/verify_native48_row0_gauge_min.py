from collections import Counter
from pathlib import Path
from native48_pilot import R
import json
P=Path(__file__).parent
w=json.loads((P/'native48_row0_gauge_min.json').read_text())
c=json.loads((P/'native48_row0_support_cycles.json').read_text())
A={e:int(n) for e,n in R[0].items()}
B={tuple(e):n for e,n in w['representative']}
D={tuple(e):n for e,n in w['dual']}
phi={tuple(x):v for x,v in w['potential']}
def shift(e):
 return tuple((z+(i==e[4]))%16 for i,z in enumerate(e[:4]))
rebuild=A.copy()
for x,v in phi.items():
 for d in range(4):
  y=tuple((z-(i==d))%16 for i,z in enumerate(x))
  for e,sg in [(x+(d,),1),(y+(d,),-1)]:
   rebuild[e]=rebuild.get(e,0)+sg*v
assert B=={e:v for e,v in rebuild.items() if v}
bal=Counter()
for e,p in D.items():
 assert abs(p)==1
 bal[e[:4]]+=p;bal[shift(e)]-=p
assert all(v==0 for v in bal.values())
assert sum(A.get(e,0)*p for e,p in D.items())==sum(map(abs,B.values()))==83
seen=set();weights=[]; lengths=[]
for cx in c['cycles']:
 es=[tuple(e) for e in cx]
 assert sum(e in B for e in es)==1
 base=es[0][:4];cur=shift(es[0]);s=A.get(es[0],0)
 assert es[0] not in seen;seen.add(es[0])
 for e in es[1:]:
  assert e not in seen;seen.add(e)
  x,y=e[:4],shift(e)
  if cur==x:s+=A.get(e,0);cur=y
  elif cur==y:s-=A.get(e,0);cur=x
  else:raise AssertionError('disconnected cycle')
 assert cur==base and s
 weights.append(abs(s));lengths.append(len(es))
assert len(weights)==len(B)==82
assert all(abs(v)<=2 for v in B.values()) and sum(v*v for v in B.values())==85
print(json.dumps(dict(certified_global_support=82,certified_global_L1=83,
 cycle_length_histogram=Counter(lengths),absolute_circulation_histogram=Counter(weights),
 support_before=85,support_after=82,sum_of_squared_mark_weights=85,dual_edges=len(D)),indent=2))
