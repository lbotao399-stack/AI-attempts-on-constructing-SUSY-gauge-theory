import sys,hashlib,types,unittest
from itertools import combinations,product
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
import native_cofactor_bridge as b
import gaussian_onefactor as f

path=Path(sys.argv.pop(1))
pins={"ward_sample":"888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d",
      "wilson_gauge":"fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e",
      "hermitian":"3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013"}
local={k:(path/(k+'.py')).read_bytes() for k in pins}
assert all(hashlib.sha256(local[k]).hexdigest()==v for k,v in pins.items())
for k in ("wilson_gauge","hermitian","ward_sample"):
 m=types.ModuleType(k);m.__file__=str(path/(k+".py"));sys.modules[k]=m
 txt=local[k].decode()
 if k=="ward_sample":
  gate='    if np.max(abs(channels.imag)) > 2e-9 * max(1, np.max(abs(channels.real))):\n        raise ArithmeticError("Complex Ward projections")\n    return channels.real\n'
  assert txt.count(gate)==1
  txt=txt.replace(gate,"    return channels\n") # expose arbitrary synthetic complex values
 exec(compile(txt,m.__file__,'exec'),m.__dict__)
from ward_sample import projections
def rpf(A):
 if not A:return b.g(1)
 return sum(((-1)**(j+1)*A[0][j]*rpf([[A[k][l] for l in range(1,len(A)) if l!=j]
            for k in range(1,len(A)) if k!=j]) for j in range(1,len(A))),b.g(0))
def cof(A):
 n=len(A);C=[[b.g(0)]*n for _ in A]
 for i,j in combinations(range(n),2):
  C[i][j]=(-1)**(i+j+1)*rpf([[A[k][l] for l in range(n) if l not in (i,j)] for k in range(n) if k not in (i,j)])
  C[j][i]=-C[i][j]
 return C
def blk(e):
 n=2*len(e);A=[[b.g(0)]*n for _ in range(n)]
 for i,x in enumerate(e):A[2*i][2*i+1]=b.g(x);A[2*i+1][2*i]=-b.g(x)
 return A
def shear(e):
 A=blk(e);n=len(A)
 H=[[b.g(1) if i==j else b.g((Q((i+2*j)%11-4,19),Q((3*i+j)%7-3,23))) if i<j else b.g(0) for j in range(n)] for i in range(n)]
 return [[sum((H[i][k]*A[k][l]*H[j][l] for k in range(n) for l in range(n) if A[k][l]),b.g(0))
          for j in range(n)] for i in range(n)]
def complex_(z):return complex(float(z.re),float(z.im))

class Integration(unittest.TestCase):
 def test_Gaussian_reference_all_branches(self):
  for e in ([(2,1),(3,2)],[(0,0),(2,1),(-2,3)],[(0,0),(0,0),(3,2)]):
   A=shear(e);q=f.factor(A);C=cof(A);n=len(A);self.assertEqual(q.vacuum,rpf(A))
   if q.corank==2:self.assertTrue(any(v for z in C for v in z))
   for i,j in combinations(range(n),2):
    u=[int(k==i) for k in range(n)];v=[int(k==j) for k in range(n)]
    self.assertEqual(q.insertion(u,v),C[i][j])
    if q.corank==2:self.assertEqual(q.fast_corank2()(u,v),C[i][j])
 def test_native_N2_shape_one_Gaussian_factor_18_channels(self):
  A=shear([(0,0),(1,1),(-2,3),(3,-1)])
  ids=[0,3,6,9,8*12,8*12+3,8*12+6,8*12+9]
  dim=12*16
  # Formal block-direct-sum fixture. 184 spectator coordinates in independent unit-Majorana pairs.
  # Det orientation of the interleaving stays explicit; no 192×192 matrix or native field operator is factored.
  rest=[i for i in range(dim) if i not in ids]
  order=ids+rest
  orientation=(-1)**sum(i>j for k,i in enumerate(order) for j in order[k+1:])
  q=f.factor(A);self.assertEqual(q.corank,2);self.assertFalse(q.vacuum)
  C=cof(A);self.assertFalse(rpf(A))
  apply=q.fast_corank2()
  n_calls=0
  def backend(u,v):
   nonlocal n_calls
   n_calls+=1
   u=dict(u);v=dict(v)
   return orientation*apply([u.get(i,0) for i in ids],[v.get(i,0) for i in ids])
  F=[[[Q((i+2*p+3*j)%17-7,19) for j in range(3)] for p in range(6)] for i in range(16)]
  raw,mark=b.n2_project(F,0,q.vacuum,backend)
  self.assertEqual(raw,b.g(0));self.assertEqual(set(mark),set(b.LABELS))
  self.assertEqual(sum(bool(x) for x in mark.values()),17)
  self.assertLessEqual(n_calls,216)
  # Direct complementary minors give K=-Pf(A) A^-1 on the active space, zero for spectators.
  # Combine with the actual C columns to get weighted source propagators without any solve.
  prop=np.zeros((16,4,3,12),complex)
  for i,gi in enumerate(ids):
   for j in range(12):
    w=sum((-orientation*C[i][ids.index(k)]*c for k,c in b.charge_source(0,j) if k in ids),b.g(0))
    prop.reshape(dim,12)[gi,j]=complex_(w)
  E=projections(np.asarray(F,dtype=float),prop,(np.asarray(b.N2_COORDS),None,None),0)
  np.testing.assert_allclose(np.asarray([complex_(mark[k]) for k in b.LABELS]).reshape(3,3,2),E,atol=1e-12,rtol=0)
  for k,s in product(("chi","T","S"),(0,1)):
   self.assertEqual(mark["full",k,s],mark["electric",k,s]+mark["magnetic",k,s])
  print("fixture: 1 active 8×8 Gaussian factor;",n_calls,"border contractions;",sum(bool(x) for x in mark.values()),"/18 nonzero")
 def test_strict_N2_shape_or_origin(self):
  F=[[[0]*3 for _ in range(6)] for _ in range(16)]
  for field,o in [(F[:-1],0),(F,1),(F,8),(F,True),([[[0]*2]*6]+F[1:],0)]:
   with self.assertRaises(ValueError):b.n2_project(field,o,0,lambda *_:None)
if __name__=="__main__":unittest.main(verbosity=2)

