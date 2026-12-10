"""Independent exact algebra fixtures for cofacial joint coefficient suppression."""
from fractions import Fraction as F
from itertools import product
from hashlib import sha1
from pathlib import Path
from math import factorial
from collections import defaultdict
HERE=Path(__file__).resolve().parent
for name,sub,pin in [
 ('cofacial122.md','r122_research','17e34aa8ef498256676aca8958c1bd5f21cf2f64'),
 ('middle122.md','r122_research','9da9e3fa5fe5e1f32219efbff0ebf6679036c6e5'),
 ('polar122.md','r122_research','0bd69f540d55eb608aeaf3bc8b4e3733a8fcb72a'),
 ('temporal122.md','r122_research','10432944961d05af15cff8e53dbaf5e445a4510c')]:
 p=HERE/name if (HERE/name).exists() else HERE.parent/sub/name
 b=p.read_bytes();assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==pin,name
# Exact Haar integration on S^3 of a polynomial with Gaussian-rational coeffs.
Z=(F(0),F(0));ONE=(F(1),F(0))
def cadd(a,b):return (a[0]+b[0],a[1]+b[1])
def cmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def smul(a,b):return (a[0]*b,a[1]*b)
unit=(0,0,0,0);M1={unit:ONE}
def pmul(a,b):
 c=defaultdict(lambda:Z)
 for m,u in a.items():
  for n,v in b.items():
   k=tuple(x+y for x,y in zip(m,n));c[k]=cadd(c[k],cmul(u,v))
 return c
def odd_df(n):return __import__('functools').reduce(lambda a,b:a*b,range(1,n+1,2),1)
def haar(m):
 if any(x%2 for x in m):return F(0)
 a=__import__('functools').reduce(lambda x,y:x*odd_df(y-1),m,1)
 k=sum(m)//2
 return F(a,2**k*factorial(k+1))
def integral(a):
 v=Z
 for m,c in a.items():v=cadd(v,smul(c,haar(m)))
 return v
def variables():
 return [{tuple(int(i==j) for j in range(4)):ONE} for i in range(4)]
def mono(v,m):
 out=M1
 for p,n in zip(v,m):
  for _ in range(n):out=pmul(out,p)
 return out
# Left multiply real quaternion variables by (cosh y,i sinh y,0,0) (axis e1).
# True inverse changes the sign of sinh. In complex quaternion components
# g q=(c q0 - i s q1,c q1+i s q0,c q2-i s q3,c q3+i s q2).
def qshift(c,s):
 v=variables(); rows=[]
 for a,b,sgn in [(0,1,-1),(1,0,1),(2,3,-1),(3,2,1)]:
  rows.append({next(iter(v[a])):(c,F(0)),next(iter(v[b])):(F(0),sgn*s)})
 return rows
moms=[(1,0,1,0),(0,2,0,1),(1,1,1,1),(2,0,1,0),(0,0,1,2),(2,1,0,1),(1,0,0,0)]
checks=0
for x in [F(1,100),F(1,30),F(1,7)]:
 c=(1+x*x)/(1-x*x);s=2*x/(1-x*x)
 for m,n in product(moms,repeat=2):
  assert integral(pmul(mono(qshift(c,s),m),mono(variables(),n)))==integral(pmul(mono(variables(),m),mono(qshift(c,-s),n)))
  checks+=1
# All relevant faces of original 4D cubic torus, selecting spatial variables
# at two successive clocks over t=Nt-1/0 to include seam incidences.
L=4;D=4
def move(p,i):return tuple((x+int(j==i))%L for j,x in enumerate(p))
Ps=list(product(range(L),repeat=D))
faces=[((p,i),(move(p,i),j),(move(p,j),i),(p,j)) for p in Ps for i in range(D) for j in range(i+1,D)]
edges=[(p,i) for p in Ps for i in range(3)]
rosters=0;actual_max=0
for tau in range(L):
 for wide in [False,True]:
  E={e for k,e in enumerate(edges) if e[0][3] in (tau,(tau+1)%L) and (wide or (k*k+5*tau+k)%7<3)}
  counts=[len(set(face)&E) for face in faces]
  inc=defaultdict(int)
  for face,n in zip(faces,counts):
   for e in set(face)&E:inc[e]+=n
  assert max(inc.values())<=19
  actual_max=max(actual_max,max(inc.values()))
  for seed in range(5):
   w={e:F((k*k+seed*k+7)%9,1000) for k,e in enumerate(sorted(E))}
   assert sum(sum(w[e] for e in set(face)&E)**2 for face in faces)<=19*sum(x*x for x in w.values())
   rosters+=1
assert actual_max==19
assert F(1,2)+F(1,100)/(24*(1-F(1,100)))<F(10,19)
assert 4*F(16,100)/10==F(64,1000)<F(1,10)
assert F(8)*F(19,20)/10>F(3,4)
print(f'PASS: four frozen inputs; {checks} exact complex Haar bilinear transpose fixtures; {rosters} true 4D two-clock face bounds (max incidence {actual_max}), cosh and cofacial spin-gain constants')
