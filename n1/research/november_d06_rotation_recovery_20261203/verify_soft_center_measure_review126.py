"""Independent exact orbit extension and conditional-sigma-field guards."""
from itertools import product
from fractions import Fraction as F
from collections import defaultdict
import random
rng=random.Random(126142)
# Genuine cubical restrictions, arbitrary site signs incl whisker points, plus common holonomy.
checks=0
for n_s,w in [(3,(2,3,4,2)),(3,(3,2,2,2,4,3))]:
 n=sum(w);cells=[i for i,t in enumerate(w) for _ in range(t)]
 V=list(product(range(n),range(n_s),range(n_s),range(n_s)))
 def plus(v,d):
  u=list(v);u[d]=(u[d]+1)%(n if d==0 else n_s);return tuple(u)
 def wrap(v,d,b):return bool(d>0 and v[d]==n_s-1 and b[d-1])
 for p in range(2):
  E=[(v,d) for v in V if cells[v[0]]%2==p for d in range(4)]
  for b in product(range(2),repeat=3):
   g={v:rng.randrange(2) for v in V}
   signs={(v,d):g[v]^g[plus(v,d)]^wrap(v,d,b) for v,d in E}
   # Decode restricted coboundary by a graph walk; no face matrix rank formula.
   nbr=defaultdict(list)
   for (v,d),s in signs.items():
    u=plus(v,d);c=s^wrap(v,d,b)
    nbr[v].append((u,c));nbr[u].append((v,c))
   new={};nb=0
   for v in nbr:
    if v in new:continue
    new[v]=0;q=[v];nb+=1
    while q:
     u=q.pop()
     for x,c in nbr[u]:
      val=new[u]^c
      if x in new:assert val==new[x]
      else:new[x]=val;q.append(x)
   assert nb==len(w)//2
   # Extend independently across all missing sites; actual recovered FULL cochain flat
   for v in V:new.setdefault(v,0)
   z={(v,d):new[v]^new[plus(v,d)]^wrap(v,d,b) for v in V for d in range(4)}
   assert all(z[e]==s for e,s in signs.items())
   assert all((z[v,d]^z[plus(v,d),l]^z[plus(v,l),d]^z[v,l])==0 for v in V for d in range(4) for l in range(d))
   checks+=1
# Finite invariant conditional model: local site signs per side + common winding.
bits=list(product(range(2),repeat=5)) # adjoint label a; lift t1,t2 plus free site signs s1,s2
def obs(x):return (x[0],x[1]^x[2])
hist=[];score={}
for x in bits:
 for y in bits:
  if x[0]==y[0] and x[1]^x[2] and y[1]^y[2]:continue # invariant local toy gate
  w=1+(x[1]^y[1])+(x[2]^y[2])+2*(x[0]^y[0])
  f=(x[1]^y[2])+(x[0]^y[0])
  hist.append((x,y,w,f))
for s in range(2):
 ds=defaultdict(lambda:[0,0]);db=defaultdict(lambda:[0,0])
 for x,y,w,f in hist:
  k=(x,y)[s]
  for a in [ds[k],db[obs(k)]]:a[0]+=w*f;a[1]+=w
 assert all(F(*ds[k])==F(*db[obs(k)]) for k in ds)
# Hidden disconnected rectangles can indeed carry an exact shared mode; overlapping
# row or column supports force transitive gluing, not separate independent labels.
rect=[({0,1},{0,1}),({2,3},{1,2}),({3},{3}),({4,5},{4,5})]
sets=[{i} for i in range(len(rect))]
for i in range(len(rect)):
 for j in range(i):
  if any(rect[i][k]&rect[j][k] for k in range(2)):
   S=sets[i]|sets[j]
   for r in S:sets[r]=S
assert sets[0]=={0,1,2} and sets[-1]=={3}
kappa=F(109845,64000);assert 4*kappa-4==F(45845,16000)>F(14,5)
for B in range(1,12):
 for l in [F(1),F(3,2),F(2)]:
  L=l*l*B;t=2*L/l
  assert t*t+2*t/l+2/(l*l)==4*B*L+4*B+2*B/L<=10*B*L
print(f'PASS {checks} actual 4D flat cochain reconstructions/whisker extensions, {len(hist)} invariant positive finite conditional histories on both parity sides, component-gluing & rare-gate envelope guards.')
