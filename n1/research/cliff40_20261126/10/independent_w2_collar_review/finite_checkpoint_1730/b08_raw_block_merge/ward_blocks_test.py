from ward_blocks import *
import zlib, unittest
T='/tmp/ward-direct-target.b7L2H3/target.py'
N='/tmp/susy-near-zero-archive.FvCEaK'
v,m=init(T,N)
z=[[[0,0] for _ in range(3)] for _ in range(3)]
s=[[[1,0],[1,2],[1,3]] for _ in range(3)]
def line(r):
 x=v.enc(r);return x+b' '+str(zlib.crc32(x)).encode()+b'\n'
def fixture(mass,seed,e,edit=lambda x: x):
 job=f'fixture-{e}'
 tag=v.bind(mass,seed,job,m)
 base=dict(m=v.mass64(mass),sign=1,log_abs_pf=1.,negative_even_inertia=3888,
  source_residual=1e-16,minimum_abs_pivot=1.,plaquette_price=.1,channels=z)
 start=dict(tag,kind="start",step=0,current=base)
 b=dict(tag,kind="batch",step=288,retained=32,accepted=15,negative=0,
  min_trial_pivot=1.,max_trial_residual=1e-16,current=base,
  sum_abs_clipped=s,sum_signed_clipped=s,clip_hits=z)
 data=line(start)+line(edit(b))+b''.join(line(dict(b,step=k)) for k in range(320,4353,32))
 return dict(mass_exact=mass,seed=seed,job=job,execution_id=e,launch_grant_sha256=H(e.encode()),
       result_sha256=H(data),receipt_kind='full-direct-v2'),data
def ledger(pairs,purpose='fixture-only'):
 return v.enc(dict(schema='B08-result-custody-v1',purpose=purpose,
    manifest_sha256=H(v.enc(m)),runs=[e for e,a in pairs]))
def run(pairs,snaps=None):
 h=ledger(pairs)
 return merge_custodied(v,m,h,H(h),[{e['execution_id']:a for e,a in pairs}] if snaps is None else snaps,fixture_only=True)
class Tst(unittest.TestCase):
 def test_native_split_and_exact(self):
  a,b=fixture('0',731002,'a'),fixture('-1/82944',731258,'b')
  out=run([a,b],[{'a':a[1]},{'b':b[1]}])
  self.assertFalse(out['inferential_acceptance']);self.assertFalse(out['all_retention_budget_complete'])
  for mass in ('0','-1/82944'):
   r=out['masses'][mass]
   self.assertEqual((r['kept'],r['mh_accepted'],r['complete_seed_count'],r['preregistered_budget']),(4096,1920,1,32768))
   self.assertEqual(r['clipped_empirical']['decks']['magnetic']['ratio'],(Q(1,2),)*2)
  self.assertIsNone(out['masses']['-1/41472']['clipped_empirical'])
 def test_no_prior_authority(self):
  a=fixture('0',731002,'a');h=ledger([a])
  with self.assertRaises(ValueError):merge_custodied(v,m,h,H(h),[{'a':a[1]}])
  with self.assertRaises(ValueError):merge_custodied(v,m,h,'a'*64,[{'a':a[1]}],fixture_only=True)
 def test_no_snapshot_overlap(self):
  a=fixture('0',731002,'a')
  with self.assertRaises(ValueError):run([a],[{'a':a[1]},{'a':a[1]}])
  with self.assertRaises(ValueError):run([a,fixture('0',731002,'b')])
 def test_no_hash_or_partial_substitution(self):
  a=fixture('0',731002,'a')
  with self.assertRaises(ValueError):run([a],[{'a':a[1][:-32]}])
  with self.assertRaises(ValueError):run([a],[{'unknown':a[1]}])
 def test_no_old_corner_mass_or_qualification(self):
  for edit in (lambda x:dict(x,base=x['current']),lambda x:dict(x,protocol='B08-direct-qualification-v1'),
     lambda x:dict(x,mass_binary64_ratio=[0,1]),lambda x:dict(x,beta=4)):
   a=fixture('-1/82944',731258,'a',edit)
   with self.assertRaises(ValueError):run([a])
 def test_negative_sign_sum_incompatible_even_within_basic_cap(self):
  a=fixture('-1/82944',731258,'a',lambda x:dict(x,sum_abs_clipped=s,sum_signed_clipped=z))
  with self.assertRaisesRegex(ValueError,'residence'):run([a])
 def test_empty_execution_has_zero_evidence(self):
  a=fixture('0',731002,'a')
  out=run([a],[])
  self.assertTrue(all(r['kept']==0 and r['clipped_empirical'] is None for r in out['masses'].values()))
if __name__=='__main__':unittest.main(verbosity=2)
