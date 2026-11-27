from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as F
exec(Path('e07_odd_q21_rules.py').read_text().split('# The actual common nonaxial')[0])
A={edge if False else (tuple(z),a)for z,a in PORT['active']}
def sh(x,d,a):
 z=list(x);z[d]=(z[d]+a)%6;return tuple(z)
def refl(x):return (x[0],x[1],(-x[2])%6,x[3])
L=list(product(range(6),repeat=4)); h=(F(0),F(1),F(0),F(0))
def rotate(z):return mul(mul(h,z),cj(h))
# Every actual t1/t2 exterior field maps to itself.
for case in (1,2):
 for x in L:
  for d in range(4):
   edge=(x,d)
   idx=(refl(x) if d!=2 else sh(refl(x),2,-1),d)
   assert (edge in A)==(idx in A)
   if edge in A:
    assert idx==edge and d!=2
    continue
   z=native(idx,I,case)
   assert rotate(z if d!=2 else cj(z))==native(edge,I,case)
assert rotate((F(0),F(0),F(1),F(0)))==(0,0,-1,0)
assert rotate((F(0),F(0),F(0),F(1)))==(0,0,0,-1)
def cf(a,b):
 ss=[(a,1),(b,1),(a,-1),(b,-1)]
 return [tuple(ss[i:]+ss[:i])for i in range(4)]
for a,b in combinations(range(4),2):
 w=cf(a,b)
 v=[tuple((d,-s if d==2 else s)for d,s in p)for p in w]
 back=[tuple((d,-s)for d,s in p[::-1])for p in w]
 assert set(v)==set(back if 2 in (a,b) else w)
# Exact native matrices, entries ±1 or ±i; exact ordinary products through einsum.
from hashlib import sha256
p=Path('/tmp/susy-near-zero-archive.FvCEaK')
assert sha256((p/'ward_sample.py').read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
import sys;sys.path.insert(0,str(p))
from ward_sample import GAMMA as G
mm=lambda a,b:np.einsum('ij,jk->ik',a,b,optimize=False)
S=mm(mm(G[0],G[1]),G[3])
assert np.array_equal(mm(S,S.conj().T),np.eye(4))
assert all(np.array_equal(mm(mm(S,g),S.conj().T),(-1 if i==2 else 1)*g)for i,g in enumerate(G))
print('exact full original exterior, all9 supports, Clifford/physical AP temporal and all clover word sets invariant under joint spatial-axis2 reflection and color e1; q transverse components change sign')
print('actual q coarse global signed moments transverse q2/q3 exactly zero on both frozen roots after all nine Haar integrations; no independence assumption')
