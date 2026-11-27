from itertools import combinations
from collections import Counter
import json
H=json.load(open('native48_orbit_shell_hypergraph.json'));V={tuple(e['site']) for e in H['odd_vertices'] if e['region']=='V928'}
c=lambda x:tuple(a%2 for a in x)+(sum(a//2 for a in x)%2,)
C=sorted({c(x) for x in V});ic={c:i for i,c in enumerate(C)};J={v:ic[c(v)] for v in V}
core=((1,0,1,1,0),(1,0,1,1,1));k=sum(1<<ic[g] for g in core)
adj={p:set() for p in V};w=Counter(J.values())
for f in H['C1_factors']:
 p={tuple(e['site']) for e in f['odd'] if tuple(e['site']) in V}
 for q in p:adj[q].update(p-{q})
bad={ (1<<J[x])|(1<<J[y])|(1<<J[z]) for x in V for y,z in combinations(adj[x],2)}
oks=[]
for m in range(1<<16):
 if m&k!=k or any(m&b==b for b in bad):continue
 selected={x for x in V if m>>J[x]&1};pv=sum(len(adj[x]&selected) for x in selected)//2
 oks.append((len(selected),pv,m))
mx=max(t[0] for t in oks);wins=[(n,e,[g for i,g in enumerate(C) if m>>i&1]) for n,e,m in sorted(oks,reverse=True) if n==mx]
assert wins
print(json.dumps(dict(bad_pair_or_triple_color_masks=len(bad),total_masks_checked_with_two_core=16384,
 matching_compatible_extensions=len(oks),maximum_vertices=mx,matching_winners=wins,
 numerical_third_and_later_color_jets_not_run=True,core=core),indent=2))
