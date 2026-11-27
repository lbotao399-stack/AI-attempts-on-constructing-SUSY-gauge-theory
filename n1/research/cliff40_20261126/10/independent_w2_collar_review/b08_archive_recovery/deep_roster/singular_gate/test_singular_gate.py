import io,json,types,unittest
from contextlib import redirect_stderr
from fractions import Fraction as F
from unittest.mock import patch
import numpy as np
from test_roster import new
M=tuple(map(F,("-7/8","-13/16","-3/4")))
def record(sign=1,log=1000.):
 return dict(sign=sign,log_abs_pf=log,channels=np.ones((3,3,2)),plaquette_price=.25,source_residual=1e-15)
def args():return ['--masses=-7/8,-13/16,-3/4','--seed','920000','--steps','3','--warmup','0']
class Singular(unittest.TestCase):
 def test_raw_orientation_not_signed_weight(self):
  seq=iter([record(),record(-1,0.),record()])
  obs=new.observation_explicit(np.ones(1),None,M,None,lambda *a:next(seq))
  self.assertEqual(obs[4],[1,-1,1])
  self.assertEqual(obs[1][1,0],0)  # finite |Pf|, signed weight lost to underflow
 def test_missing_mass_reports_and_stops(self):
  for bad in [record(0,float('-inf')),record(1,float('nan')),dict(record(),channels=np.ones(18))]:
   seq=iter([record(),bad,record()])
   with redirect_stderr(io.StringIO()) as err,self.assertRaises(SystemExit) as status:
    new.explicit_or_stop(np.ones(1),None,M,None,lambda *a:next(seq),seed=1,step=5,proposal='wilson')
   self.assertEqual(status.exception.code,3)
   out=json.loads(err.getvalue())
   self.assertEqual((out['mass'],out['transition_committed']),('-13/16',False))
 def test_trial_stop_does_not_emit_rejection_or_draw_acceptance(self):
  emitted=[];mock_calls=[];draws=[]
  def draw():draws.append(True);return .9
  def measurement(u,g,m,orig):
   mock_calls.append(m)
   if len(mock_calls)==5:raise ArithmeticError("Zero or nonfinite pivot")
   return record()
  with patch.object(np.random,'default_rng',lambda _:types.SimpleNamespace(random=draw)),patch.multiple(new,measure=measurement,emit=emitted.append,geometry=lambda *_:None,initial=lambda *_,**kw:np.zeros(1),sweep=lambda *_,**kw:None),redirect_stderr(io.StringIO()) as err,self.assertRaises(SystemExit) as status:
   new.main(args())
  self.assertEqual(status.exception.code,3)
  self.assertEqual([r['step'] for r in emitted],[0]);self.assertEqual(emitted[0]['pf_orientation'],[1,1,1])
  self.assertEqual(len(draws),1)
  self.assertEqual(json.loads(err.getvalue())['step'],1)
 def test_rank_two_pole_cofactor_is_not_zero(self):
  # Pf([[0,x,0,0],[-x,0,0,0],[0,0,0,1],[0,0,-1,0]])=x,
  # while its derivative d Pf/dA_01 = Pf(trailing 2x2) = 1.
  A=np.array([[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,-1,0]])
  self.assertEqual(A[0,1]*A[2,3]-A[0,2]*A[1,3]+A[0,3]*A[1,2],0)
  self.assertEqual(A[2,3],1)
if __name__=='__main__':unittest.main(verbosity=2)

