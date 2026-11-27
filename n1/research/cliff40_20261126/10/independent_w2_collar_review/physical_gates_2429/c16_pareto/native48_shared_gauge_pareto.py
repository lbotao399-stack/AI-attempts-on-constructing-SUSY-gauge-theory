from native48_shared_gauge import *
from itertools import combinations
def nn(m):return sum(sum(x!=0 for x in v) for v in m.values())
def stats(m):return len(m),nn(m),max(abs(x) for v in m.values() for x in v)
def solve(cU,cI):
 m=M0.copy();phi={};W={x for e in m for x in [e[:4],nb(e[:4],e[4],1)]}
 while True:
  best=(0,)
  for x in W:
   S=star(x);base=[m.get(e,Z) for e in S]; dirs=list(S.values())
   cc={add(Z,u,-s) for u,s in zip(base,dirs) if u!=Z}
   for i in range(len(ids)):
    for u,s in zip(base,dirs):
     if u[i]:
      v=list(Z);v[i]=-s*u[i];cc.add(tuple(v))
   prevu=sum(u!=Z for u in base);previ=sum(sum(y!=0 for y in u) for u in base)
   for v in cc:
    new=[add(u,v,s) for u,s in zip(base,dirs)]
    nu=prevu-sum(u!=Z for u in new);ni=previ-sum(sum(y!=0 for y in u) for u in new)
    gain=(cU*nu+cI*ni,ni,nu,x,v,new)
    if gain>best:best=gain
  if best[0]<=0:break
  _,i,u,x,v,B=best
  phi[x]=add(phi.get(x,Z),v)
  for e,z in zip(star(x),B):
   if z==Z:m.pop(e,None)
   else:m[e]=z
 assert vols(m)==C
 return m,{x:v for x,v in phi.items() if v!=Z}
def circ(e):return tuple(sum(M0.get(b,Z)[j]*s for b,s in e) for j in range(len(ids)))
def plaq(x,i,j):return [(x+(i,),1),(nb(x,i,1)+(j,),1),(nb(x,j,1)+(i,),-1),(x+(j,),-1)]
def cycle(x,i):
 return [(nb(x,i,k)+(i,),1) for k in range(16)]
period=[]
for i in range(4):
 for x in {e[:i]+(0,)+e[i+1:4] for e in M0 if e[4]==i}:
  cy=cycle(x,i)
  if circ(cy)!=Z:period.append(cy)
P=[plaq(x,i,j) for x,i,j in C]
for z in P:assert circ(z)!=Z
cand=P+period
def pack(seed,series):
 used=set();out=[]
 for i in sorted(range(len(series)),key=lambda i:sha256(repr((seed,i)).encode()).digest()):
  a=series[i]; E={e for e,s in a}
  if not E & used:used.update(E);out.append(a)
 return out
packings=[pack(i,cand) for i in range(80)]
best=max(packings+[period],key=len)
used=set()
for cy in best:
 E={e for e,s in cy};assert not E&used and circ(cy)!=Z;used.update(E)
# Fractional support certificate: any vector-cochain must meet every
# nonzero-circulation loop. Give each loop nonnegative rational weight,
# with sum at every bond at most one.
import math
N0=420
freq=Counter(e for a in P for e,sg in a)
y=[N0//max(freq[e] for e,sg in a) for a in P]+[0]*len(period)
assert all(N0%max(freq[e] for e,sg in a)==0 for a in P)
cap=Counter(e for a in cand for e,sg in a)
cap={e:N0 for e in cap}
for a,v in zip(cand,y):
 for e,sg in a:cap[e]-=v
assert min(cap.values())>=0
for j,a in sorted(enumerate(cand),key=lambda p:sum(freq[e] for e,sg in p[1])):
 t=min(cap[e] for e,sg in a)
 if t:
  y[j]+=t
  for e,sg in a:cap[e]-=t
weight=sum(y); assert weight>=810*(N0//6)
Z0=M0.copy();xx=(4,5,5,5)
v=(-1,)+(0,)*(len(ids)-1)
for e,sg in star(xx).items():
 u=add(Z0.get(e,Z),v,sg)
 if u!=Z:Z0[e]=u
 else:Z0.pop(e,None)
cases={}
for q in ((0,1),(1,1),(10,1),(40,1),(100,1)):
 m,p=solve(*q)
 cases[str(q)]=dict(stats=stats(m),potential=sorted(p.items()))
print(json.dumps(dict(native=stats(M0),union_star_only=stats(M),single_row0_gauge_stats=stats(Z0),periodic_nonzero_straight_loops=len(period),packed_cycles=len(best),cycles=best,weighted_circuit_support_lower=math.ceil(Q(weight,N0)),weighted_circuit_capacity=N0,weighted_circuits=[[v,a] for a,v in zip(cand,y) if v],workload_pareto=cases),indent=2))
