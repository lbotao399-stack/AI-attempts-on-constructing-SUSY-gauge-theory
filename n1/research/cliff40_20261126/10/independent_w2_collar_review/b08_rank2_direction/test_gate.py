import sys,unittest
from pathlib import Path
from fractions import Fraction as Q
from sympy import Matrix,I,eye
from test_transport_rank import native
import decision as d
SRC=Path(sys.argv.pop(1))
common=dict(half_width="1/8",complement_center_gap="1",complement_derivative="0",
       offdiag_upper="1/4",offdiag_derivative="0",
       half_trace_derivative_interval=("1","1"),left=("-3/16","-3/16"),right=("1/16","1/16"))
class T(unittest.TestCase):
 def test_native_Kramers_exact(self):
  native(SRC)
  import ward_sample as w
  G=[Matrix([[int(x.real)+I*int(x.imag) for x in r] for r in M]) for M in w.GAMMA]
  B=G[1]*G[3]
  self.assertEqual(B*B.conjugate(),-eye(4))
  for M in [*G,G[0]*G[1]*G[2]*G[3]]:
   self.assertEqual(B*M.conjugate()*B.inv(),M)
 def test_shifted_inertia_fail_closed(self):
  self.assertTrue(d.inertia_gate(3890,"-1/4096","1/1000","2","1/20"))
  self.assertFalse(d.inertia_gate(3890,"1/4096","1/100","2","1/100"))
  self.assertEqual(d.center_status((3890,True),(3890,True),"1/4096"),(-1,Q(1,4096)))
  self.assertIsNone(d.center_status((3890,True),(3888,True),"1/4096"))
  self.assertIsNone(d.center_status((3890,False),(3890,True),"1/4096"))
 def test_no_guess_midpoint(self):
  z=d.bracket_step(("-3/4",-1),("0",1),[("-3/8",None)])
  self.assertEqual((z["left"][0],z["right"][0],z["shrunk"]),(Q(-3,4),0,False))
  z=d.bracket_step(("-3/4",-1),("0",1),[("-3/8",None),("-9/16",-1),("-3/16",1)])
  self.assertEqual((z["left"][0],z["right"][0]),(Q(-9,16),Q(-3,16)))
 def test_conditionally_accept_rank2(self):
  # H(m)=[[mI2,(1/4)I2],[(1/4)I2,I2]], exact scalar a=m−1/16.
  r=d.rank2_gate(**common)
  self.assertEqual(r["status"],"conditional_unique_exact_corank2")
 def test_corank6_odd_sign_flip_not_rank2(self):
  # H(m)=mI6 and any Kramers two-plane. Pf changes sign, but complement closes too.
  r=d.rank2_gate(**dict(common,complement_center_gap="1/16",complement_derivative="1"))
  self.assertEqual(r["status"],"unresolved_complement_gap")
 def test_high_order_corank2_still_not_simple(self):
  # H(m)=m³I2 ⊕ I2, a sign flip and corank two, but no strict derivative at zero.
  r=d.rank2_gate(**dict(common,half_trace_derivative_interval=("0","3"),offdiag_upper="0"))
  self.assertEqual(r["status"],"unresolved_scalar_derivative")
 def test_closed_inequality_never_passes(self):
  self.assertEqual(d.rank2_gate(**dict(common,right=("0","1/16")))["status"],"unresolved_scalar_endpoint_signs")
if __name__=="__main__":unittest.main(verbosity=2)

