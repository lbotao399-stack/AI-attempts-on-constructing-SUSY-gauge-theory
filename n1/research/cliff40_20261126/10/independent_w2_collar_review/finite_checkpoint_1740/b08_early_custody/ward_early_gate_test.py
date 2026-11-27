import unittest,subprocess,sys
from ward_early_gate import *
from ward_blocks_test import v,m,T,N,line,fixture,ledger
QP='/tmp/ward-qual-protocol.nwdkWy/qual.py'
CP='/tmp/ward-chain-confidence.6rwaf1/confidence.py'
def rel(phase):
 return v.enc(dict(schema='B08-release-v1',phase=phase,purpose='fixture-only',
 runner=QUAL if phase=='qualification' else m['runner_sha256'],manifest_sha256=H(v.enc(m)),
 runtime_sha256='1'*64,preregistered_plan_sha256='2'*64))
def qb(payload=None):
 q=module(QP,QUAL,'fixture_qualification')
 _,t,_=q.identity(v,Path(N),'0',731002,'fixture-qual')
 z=[[[0,0] for i in range(3)] for j in range(3)]
 mark=dict(m=0.0,sign=1,negative_even_inertia=3888,minimum_abs_pivot=1.,log_abs_pf=2.,
  plaquette_price=.2,source_residual=1e-16,channels=z)
 a=dict(t,kind='start',step=0,observed_steps=0,current=mark)
 b=dict(a,kind='gate',step=8,observed_steps=8,accepted=4,negative=0,min_trial_pivot=1.,max_trial_residual=1e-14)
 c=dict(b,kind='qualification_batch',step=40,observed_steps=32,sum_abs_clipped=z,sum_signed_clipped=z,clip_hits=z)
 return b''.join(map(line,[a,b,payload(c) if payload else c]))
def qverify(data,rr=None,C=None,fixture=True):
 rr=rel('qualification') if rr is None else rr
 c=v.enc(dict(release_sha256=H(rr),mass_exact='0',seed=731002,job='fixture-qual',execution_id='q',
 launch_grant_sha256='3'*64,result_sha256=H(data)))
 return qualification(v,m,QP,N,rr,H(rr),c,H(c) if C is None else C,data,fixture=fixture)
class Cases(unittest.TestCase):
 def test_known_native_fixtures_replay_and_no_launch(self):
  p=subprocess.run([sys.executable,'-B',str(Path(QP).with_name('fixture.py')),T,N],check=True,capture_output=True)
  q=json.loads(p.stdout.splitlines()[-1]); self.assertEqual((q['passed'],q['rejects']),(3,27));self.assertFalse(q['native_sampling_started'])
 def test_early_qual_health_only(self):
  r=qverify(qb());self.assertEqual((r['execution_health'],r['production_kept'],r['eligible_for_inference']),('PASS',0,False))
 def test_artifact_false_positives(self):
  directed=Path('/tmp/root-ward-directed-20261127.json').read_bytes()
  dry=Path(QP).with_name('dry.jsonl').read_bytes()
  for a in (directed,dry,qb(lambda x:dict(x,confidence='PASS')),qb(lambda x:dict(x,qualification_only=False))):
   with self.assertRaises(ValueError):qverify(a)
 def test_custody_release_and_scope(self):
  for kwargs in (dict(C='e'*64),dict(rr=rel('full')),dict(fixture=False)):
   with self.assertRaises(ValueError):qverify(qb(),**kwargs)
 def test_full_blocks_until_full_roster_and_proof(self):
  a=fixture('0',731002,'a');r=rel('full');c=v.enc(dict(release_sha256=H(r),v2_ledger=json.loads(ledger([a]))))
  x=full(v,m,CP,r,H(r),c,H(c),[{'a':a[1]}],fixture=True)
  self.assertEqual(x['masses']['0']['kept'],4096); self.assertIsNone(x['stationary_ward'])
  with self.assertRaises(ValueError):full(v,m,CP,r,H(r),c,H(c),[{'a':qb()}],fixture=True)
 def test_confidence_bound_still_vacuous(self):
  cp=module(CP,CONF,'conf_receipt')
  x=cp.interval([0]*8,cp.T,111,Q(1,20),bias=0)
  self.assertEqual(x['stationary'],[-cp.T,cp.T])
  self.assertGreater(x['sampling_radius'],cp.T)
if __name__=='__main__':unittest.main(verbosity=2)
