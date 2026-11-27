from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import factorial
from itertools import product
import json
L=6; A=list(product(range(L),repeat=3)); e=[]
steps=[tuple((i==j)*sgn for i in range(3)) for j in range(3) for sgn in [-1,1]]
directions=lambda x,y:sum(a!=b for a,b in zip(x,y))
wrap=lambda p:tuple(x%L for x in p); move=lambda p,d:tuple(a+b for a,b in zip(p,d))
def adjacent(x,y):
 return directions(x,y)==1 and any((a-b)%L in [1,5] for a,b in zip(x,y))
record={}
twist_signs=Counter()
def walk(path,lifts,ids):
 if len(path)==6:
  for i,d in enumerate(steps):
   p=move(lifts[-1],d)
   if wrap(p)!=path[0]:continue
   label=tuple((p[i]-lifts[0][i])//L for i in range(3))
   h=tuple(x%2 for x in label)
   support=frozenset(frozenset((x,y)) for x,y in zip(path,path[1:]+path[:1]))
   uses=tuple(sorted((sum(j//2==a for j in ids+[i]) for a in range(3)),reverse=True))
   chords=sum(adjacent(path[a],path[b]) for a in range(6) for b in range(a+2,6) if (a,b)!=(0,5))
   t=(uses,chords,h)
   if support in record:assert record[support]==t
   else:record[support]=t
  return
 for i,d in enumerate(steps):
  p=move(lifts[-1],d); u=wrap(p)
  if u not in path:walk(path+[u],lifts+[p],ids+[i])
for x in A:walk([x],[x],[])
c=Counter((uses,chords) for uses,chords,h in record.values())
h=Counter(h for uses,chords,h in record.values())
assert c=={((6,0,0),0):108,((4,2,0),1):1296,((2,2,2),0):864,((2,2,2),1):2592}
assert h=={(0,0,0):4752,(1,0,0):36,(0,1,0):36,(0,0,1):36}
assert all((any(k) == (uses==(6,0,0))) for uses,chords,k in record.values())
# Count tree-compatible elementary plaquette pairs: two distinct squares cannot fit in six occupied edges.
P=[]
for x in A:
 for a,b in [(0,1),(0,2),(1,2)]:
  y,z=wrap(move(x,steps[2*a+1])),wrap(move(x,steps[2*b+1])); t=wrap(move(y,steps[2*b+1]))
  P.append(frozenset(frozenset((p,q)) for p,q in [(x,y),(x,z),(y,t),(z,t)]))
assert max(len(p&r) for i,p in enumerate(P) for r in P[i+1:])==1
# Finite rational thermal cutoff for exact six-cycles only, always keep complete matter.
N=128
H=4860*6*5**5*2*(N+1)**12*Q(2*4**(N-12),factorial(N-11))**6
assert Q(N+2,N+1)**12*Q(4,N-10)**6<Q(1,2)
F=Q(73,56)**1296*Q(11,4)**11
assert H*F*10**530<1
assert 12*H*F*10**529<1
print(json.dumps(dict(total=len(record),types={str(x):y for x,y in c.items()},flux_counts={str(x):y for x,y in h.items()},strict_native_Z_angular_tail={"nmax_ge":N,"unmarked_exp":530,"marked_exp":529})))
