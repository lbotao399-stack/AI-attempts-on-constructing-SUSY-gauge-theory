from fractions import Fraction as Q
from math import factorial
from itertools import product
import json
L=6; sites=list(product(range(L),repeat=3))
E=[]; inc={p:[] for p in sites}
for p in sites:
 for d in range(3):
  h=tuple((v+(i==d))%L for i,v in enumerate(p))
  i=len(E); E.append((p,h)); inc[p].append((i,h)); inc[h].append((i,p))
cycles=set()
for p in sites:
 for i,a in inc[p]:
  for j,b in inc[a]:
   if b==p:continue
   for k,c in inc[b]:
    if c in (p,a):continue
    for l,h in inc[c]:
     if h==p:cycles.add(tuple(sorted((i,j,k,l))))
elementary=set()
edgeidx={tuple(sorted(pair)):k for k,pair in enumerate(E)}
for p in sites:
 for d,e in [(0,1),(0,2),(1,2)]:
  move=lambda x,j:tuple((v+(i==j))%L for i,v in enumerate(x))
  a,b,c=move(p,d),move(p,e),move(move(p,d),e)
  elementary.add(tuple(sorted(edgeidx[tuple(sorted(x))] for x in [(p,a),(a,c),(c,b),(b,p)])))
assert cycles==elementary and len(cycles)==648
for n,s in [(1,20),(2,24),(9,24)]:
 assert sum(c for j,c in enumerate((8,12,4)) if j<=n)==s
assert Q(12)/(1+Q(7,85))**2<11
q=1296
M=Q(73,56)**q*Q(11,4)**11
rat=lambda N:Q(N+2,N+1)**8*Q(4,N-6)**4
assert rat(32)<Q(1,2)
out=[]
for N,p in [(80,71),(96,154),(128,335)]:
 first=Q((N+1)**8)*(Q(2*4**(N-8),factorial(N-7)))**4
 tail=648*500*2*first
 assert tail*M*10**(p+1)<1
 assert 12*tail*M*10**p<1
 out.append(dict(maximum_label_at_least=N,unmarked_lt_10_neg=p+1,marked_lt_10_neg=p))
print(json.dumps(dict(four_cycle_support=len(cycles),type='elementary plaquettes only',equal_label_local_dims=[20,24,24],rows=out)))
