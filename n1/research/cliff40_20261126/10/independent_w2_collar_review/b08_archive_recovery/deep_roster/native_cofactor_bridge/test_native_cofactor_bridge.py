import hashlib,sys,types,unittest
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import numpy as np
import native_cofactor_bridge as b
path=Path(sys.argv.pop(1))
pins={"ward_sample":"888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d",
      "wilson_gauge":"fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e",
      "hermitian":"3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013"}
files={k:(path/(k+".py")).read_bytes() for k in pins}
assert all(hashlib.sha256(files[k]).hexdigest()==v for k,v in pins.items())
for k in ("wilson_gauge","hermitian","ward_sample"):
 raw=files[k].decode();m=types.ModuleType(k);sys.modules[k]=m;m.__file__=str(path/(k+".py"))
 if k=="ward_sample":
  old='    if np.max(abs(channels.imag)) > 2e-9 * max(1, np.max(abs(channels.real))):\n        raise ArithmeticError("Complex Ward projections")\n    return channels.real\n'
  assert raw.count(old)==1
  # Observability only, for arbitrary synthetic complex probes not obeying physics; no other native logic changed.
  raw=raw.replace(old,"    return channels\n")
 exec(compile(raw,m.__file__,"exec"),m.__dict__)
import ward_sample as native
def npg(x):
    return np.array(x,dtype=object)
def cmp(a):
    return complex(float(a.re),float(a.im))
class Check(unittest.TestCase):
 def test_frozen_gamma_and_bivector(self):
  for lhs,rhs in ((b.GAMMA,native.GAMMA),(b.BIVECTOR,native.BIVECTOR)):
   a=np.vectorize(cmp,otypes=[complex])(npg(lhs))
   np.testing.assert_array_equal(a,rhs)
  for v in b.BIVECTOR:
    A=b.mul(b.trans(v),b.CHARGE);B=b.mul(b.CHARGE,v)
    self.assertTrue(all(A[i][j]==-B[i][j] for i,j in product(range(4),repeat=2)))
 def test_actual_projection_on_synthetic_Gaussian_entries(self):
   # Distinct all ages incl t±1, artificial clover and exact Gaussian propagator arrays. No native D/Pf solve.
   dates=[0,1,2,3,4,5]
   F=[[[Q((i+p+j*3)%13-6,17) for j in range(3)] for p in range(6)] for i in range(6)]
   U=[[[(Q((x+i+j)%11-5,37),Q((x+4*i+j)%13-6,53)) for j in range(12)]
       for i in range(12)] for x in range(6)]
   proj=b.projection_coefficients(F,dates)
   C=np.zeros((6,4),dtype=int);C[:,0]=dates
   fixture=np.vectorize(cmp,otypes=[complex])(npg([[[b.g(v) for v in row] for row in x] for x in U])).reshape(6,4,3,12)
   expected=native.projections(np.asarray(F,dtype=float),fixture,(C,None,None),0)
   idx=[b.charge_source(0,j) for j in range(12)]
   def backend(sink,source):
      # Border insertion identity predicts minus sign for Pf=1.
      j=idx.index(source)
      return -sum(c*b.g(U[i//12][i%12][j]) for i,c in sink)
   w,out=b.call_backend(proj,6,0,1,backend)
   self.assertEqual(w,b.g(1))
   np.testing.assert_allclose(np.asarray([cmp(out[k]) for k in b.LABELS]).reshape(3,3,2),expected,atol=5e-13,rtol=0)
   for k,s in product(("chi","T","S"),(0,1)):
       self.assertEqual(out["full",k,s],out["electric",k,s]+out["magnetic",k,s])
 def test_N2_zero_separation_keeps_native_empty_negative_slice(self):
   F=[[[Q(i+p+j+1,21) for j in range(3)] for p in range(6)] for i in range(2)]
   z=b.projection_coefficients(F,[0,1])
   for k,cols in z.items():
    self.assertTrue(any(cols))
    self.assertTrue(all((i//12==0 if k[1]=="chi" else i//12==1) for v in cols for i,_ in v))
   w=b.naive_complexity(2)
   self.assertEqual(w["charged_dimension"],192);self.assertEqual(w["max_borders_per_mass"],216)
 def test_reject_non_native(self):
   with self.assertRaises(TypeError):b.g(1.5)
   with self.assertRaises(ValueError):b.projection_coefficients([[[0]*2]*6],[0])
   with self.assertRaises(ValueError):b.call_backend({},6,0,0,lambda *_:0)
if __name__=="__main__":unittest.main(verbosity=2)

