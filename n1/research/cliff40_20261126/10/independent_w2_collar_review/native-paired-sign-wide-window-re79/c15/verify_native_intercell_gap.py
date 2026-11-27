from fractions import Fraction as F
from hashlib import sha256,sha1
from itertools import product,permutations
from pathlib import Path
import json
p=Path(__file__).resolve().parent
note=(p/'native_note15.md').read_bytes()
assert sha256(note).hexdigest()=='e22e2acfead29bab1f5a9aa0145ccd5cd23510dc827d647228435cd5062a02f1'
assert sha1(b'blob '+str(len(note)).encode()+b'\0'+note).hexdigest()=='e1a695158d0d8dc34b9537e7fa439afc77c68f79'
for name,expected in (
 ('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238'),
 ('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3')):
 s=(p/name).read_bytes();assert sha256(s).hexdigest()==expected
 assert b'qf=q/9' in s and b'm=-1/2592' in s
 assert b'-1 if c[0]==0 and d[0]==-1 else 1' in s
assert b'1,1,-1,-1,-1,-1' in (p/'verify_c15_star_projected_green.py').read_bytes()
assert b'5 if direction==1 else 0' in (p/'verify_c15_star_projected_green0.py').read_bytes()
def sh(x,k,n=1):return tuple((y+(n if a==k else 0))%6 for a,y in enumerate(x))
def eta(x):return -1 if x[0]==5 else 1
def seam(x,k):return -1 if k==0 and x[0]==5 else 1
def cg(x,k,charge):
 return seam(x,k)*(-1 if charge and k==0 and x[0]==1 else 1)
site={}
for c in product((0,3),repeat=4):
 for o in product((-1,0,1),repeat=4):
  x=tuple((a+b)%6 for a,b in zip(c,o))
  assert x not in site
  site[x]=c
  # Every original shortest path permutation lies entirely inside the same cell.
  direct=[(a,j) for a,j in enumerate(o) if j]
  for order in permutations(direct):
   y=c; wt=[1,1]
   for ax,di in order:
    z=sh(y,ax,di)
    assert all((q-b)%6 in (0,1,5) for q,b in zip(z,c))
    for charge in (0,1):
     wt[charge]*=cg(y if di==1 else z,ax,charge)
    y=z
   assert y==x and wt==[eta(x)]*2
   assert eta(x)==(-1 if c[0]==0 and o[0]==-1 else 1)
assert len(site)==1296
counts=[0,0]
for x,c in site.items():
 for a in range(4):
  y=sh(x,a); diff=site[y]!=c
  assert diff == (x[a] in (1,4))
  counts[int(diff)]+=1
  if not diff:
   assert all(cg(x,a,q)==eta(x)*eta(y) for q in (0,1))
assert counts==[3456,1728]
S={(tuple(x),a) for part in json.loads((p/'c15_forest_540_roles.json').read_text()) for x,a in part}
assert len(S)==540
SS=[(0,0,0)]+[tuple(t%6 if a==j else 0 for a in range(3)) for j in range(3) for t in (-1,1)]
T={((1,)+v,0) for v in SS}
assert len(T)==7
assert all(site[sh(x,a)]!=site[x] for x,a in S|T)
assert len({y for x,a in S|T for y in (x,sh(x,a))})==2*(540+7)
# Neumann path eigenbasis and exact tensor spectrum after signed cell gauge.
L=((1,-1,0),(-1,2,-1),(0,-1,1)); b=((1,1,1),(1,0,-1),(1,-2,1)); e=(0,1,3)
for i in range(3):
 assert [sum(a*c for a,c in zip(row,b[i])) for row in L]==[e[i]*a for a in b[i]]
 for j in range(i):assert sum(a*c for a,c in zip(b[i],b[j]))==0
lifts=[F(sum(v),2)+(int(sum(v)==0)) for v in product(e,repeat=4)]
assert len(lifts)==81 and min(lifts)==F(1,2)
gap=F(1,2)-F(1,2592)
assert gap==F(1295,2592)
cap=32*F(1,10**8)
assert gap-cap>F(4996,10000)
assert 1/gap<F(2002,1000)
assert 1+2/gap<F(5004,1000)
assert (F(12*1296,2)*cap/(gap-cap))<F(5,1000)
print('PASS actual canonical flat-interior AP cells and all intercell rotations; gap 1295/2592, inverse<2.002, original cap log<.005')
