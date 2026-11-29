from fractions import Fraction as R
from pathlib import Path
from hashlib import sha256,sha1
from itertools import product
import argparse, subprocess, sys
p=argparse.ArgumentParser()
p.add_argument('anchor',type=Path); p.add_argument('ward',type=Path)
a=p.parse_args()
def pin(p,h):
 b=p.read_bytes(); assert sha256(b).hexdigest()==h; return b
pin(a.anchor/'COHERENT.md','f6fd863f5af295a5a0a9d1cc5bf7423fd3c37e9ff6dda6311445c0c967c97850')
c=a.anchor/'check.py'
pin(c,'f2b682f52538111f343ad8b9b75e73ea1f4d994a1ce7488f9400f528a1d13075')
b=pin(a.ward,'9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9')
assert sha1(f'blob {len(b)}'.encode()+b'\0'+b).hexdigest()=='05529a8a27a14f7d99d927dc5f1daac5a51e85f5'
subprocess.run([sys.executable,'-I','-B','-W','error',str(c.resolve())],check=True)
N=36; M=12; q=(R(3,5),R(4,5)); one=(R(1),R(0))
def mul(u,v):
 return(u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0])
def leaf(a,steps):
 r=[a,0,0]; init=r[:]; u=one
 for mu,s in steps:
  if s<0: r[mu]=(r[mu]-1)%N
  v=q if mu==1 and r[0]==1 else one
  if s<0: v=(v[0],-v[1])
  u=mul(u,v)
  if s>0: r[mu]=(r[mu]+1)%N
 assert r==init
 return u[1]
def clover(a,i,j):
 A=(i,1); B=(j,1); C=(i,-1); D=(j,-1)
 return sum(leaf(a,path) for path in ((A,B,C,D),(B,C,D,A),(C,D,A,B),(D,A,B,C)))/4
assert [(x,clover(x,0,1)) for x in range(N) if clover(x,0,1)]==[(0,R(2,5)),(2,R(-2,5))]
assert all(clover(x,i,j)==0 for x in range(N) for i,j in ((0,2),(1,2)))
G=list(product(range(0,N,3),repeat=3)); phases=list(product(range(3),repeat=3))
supports={s:frozenset(tuple((x[i]+s[i])%N for i in range(3)) for x in G) for s in phases}
assert len(set(supports.values()))==27 and len(set.union(*(set(v) for v in supports.values())))==N**3
def put_paths(s):
 return frozenset((tuple((x[i]+(l if i==mu else 0))%N for i in range(3)),mu) for x in supports[s] for mu in range(3) for l in range(3))
assert len({put_paths(s) for s in phases})==27
assert R(sum(x[0]==0 for x in G),len(G))==R(1,12)
# Three counts encode a0+a1ω+a2ω²; (a0−a2,a1−a2) is the exact Z[ω] representation.
for x in phases:
 for y in phases:
  n=[0,0,0]
  for k in phases: n[sum((y[i]-x[i])*k[i] for i in range(3))%3]+=1
  assert (n[0]-n[2],n[1]-n[2])==((27,0) if x==y else (0,0))
print('PASS pinned CW/anchor, native aj clover at x_a=0,2 only; exact phase-zero orbit=1/12')
print('PASS 27 literal path phases and exact ordered matching DFT; independent mean keeps k=0 only')

