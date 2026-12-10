"""Independent exact taboo walk, cavity and mixed-selection audit; finite parts only."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from pathlib import Path
from hashlib import sha1
root=Path(__file__).resolve().parent
for p,h in [('dense126.md','730d5346b8f1f2f159bac1d3f6ddafef6a1b0d49'),('Dense126.lean','1e0d98ee5f2fad6d563e05f1f33542dc9847ec75'),('verify_dense126.py','1088bc5097bd837d290a40ba57c5251bf53dcfbb')]:
 b=(root/p).read_bytes();assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h
# A killed walk rather than unconditioning by a renewal equation: absorb each
# orientation of the actual target bond immediately upon traversal.
D=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
first=[0];alive={(1,0,0,0):1}
for k in range(1,29):
 nxt=defaultdict(int);hit=0
 for (x,y,z,i),cnt in alive.items():
  for j,(dx,dy,dz) in enumerate(D):
   if j==(i^1):continue
   if y==0 and z==0 and ((x==0 and j==0) or (x==1 and j==1)):
    hit+=cnt; continue
   X,Y,Z=x+dx,y+dy,z+dz
   if min(abs(X),abs(X-1))+abs(Y)+abs(Z)<=28-k:
    nxt[X,Y,Z,j]+=cnt
 first.append(hit);alive=nxt
assert first[4:9]==[4,16,44,256,748]
assert first[28]==12713396484360016
# Independent forward multiplicities for one incoming direction; vary target
# bond freely over all translations and rotations, giving both-orientation suffix max.
cnt={(0,0,0,0):1}
for k in range(16):
 nxt=defaultdict(int)
 for (x,y,z,i),m in cnt.items():
  for j,(a,b,c) in enumerate(D):
   if j!=i^1:nxt[x+a,y+b,z+c,j]+=m
 cnt=nxt
def reverse_target(x,y,z,j):
 a,b,c=D[j];return x-a,y-b,z-c,j^1
top=max(m+cnt.get(reverse_target(*t),0) for t,m in cnt.items());assert top==141948996
cases=[('1',340,48),('1.05',263,64),('1.1',204,80),('1.2',123,120),('1.3',72,210),('1.35',52,320)]
for v,u,d in cases:
 q=Q('.13668')*Q(v)*Q('1.001')*Q('1.00002');rho=5*q
 K=sum(a*q**k for k,a in enumerate(first))+Q(top,5**16)*rho**29/(1-rho)+rho**(d+1)/(1-rho)
 assert u*K<Q('.9997') and rho<1
# Finite-tree radial recurrence for the exact integer multiplicity of a single
# freely reduced ordinary path on a d-regular cover versus a degree-one pruned component.
m=[1];steps=18
for k in range(1,steps+1):
 m=[(6*(m[1] if len(m)>1 else 0) if j==0 else (m[j-1] if j-1<len(m) else 0)+5*(m[j+1] if j+1<len(m) else 0)) for j in range(k+1)]
 if k>=2:
  assert m[k]==1
  assert m[0 if k%2==0 else 1]>1
# An exact additional two-clock sparse-pattern effort test for all graded configurations
# of two squares of four sites total: in a pruned graph only subset witnesses pay.
def best(x):return max(x[0]+x[2],x[1],x[3])  # predeclared compatibility has one nontrivial pair
from functools import lru_cache
@lru_cache(None)
def paid(x):
 A=x[:4];B=x[4:];T=sum(x);P=best(A)+best(B)
 return int((T+4*P>=18 or 3*T>=24) and max(A)>0 and max(B)>0)
# Exhaust all binary high-spin sites; check that every nonzero Boolean coefficient
# implies a paid subconfiguration and preserves a compatible maximizing pair.
def restrict(x,g):return tuple(a if g>>i&1 else 0 for i,a in enumerate(x))
def masks(m):
 k=m
 while True:
  yield k
  if not k:return
  k=(k-1)&m
for vals in [(1,2,1,2,1,3,2,1),(3,1,1,1,2,2,1,2)]:
 coef=[]
 for g in range(256):
  c=sum((-1)**((g^h).bit_count())*paid(restrict(vals,h)) for h in masks(g));coef.append(c)
  if c:assert paid(restrict(vals,g)) and abs(c)<=2**g.bit_count()
  assert sum(coef[h] for h in masks(g))==paid(restrict(vals,g))
print('PASS independent absorbing walk lengths 1..28, 16-step two-target forward maximum, all six exact tilted renewal margins, 512 multi-clock witness tables, pruned/regular strict-comparison guards.')
