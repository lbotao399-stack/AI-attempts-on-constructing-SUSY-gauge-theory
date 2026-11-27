import copy,io,gzip,hashlib,json,tempfile,unittest,zlib
from contextlib import redirect_stderr,redirect_stdout
from pathlib import Path
from unittest.mock import patch
import analyze_explicit_ward as a
def sig(ms):return hashlib.sha256(json.dumps(ms,separators=(",",":")).encode("ascii")).hexdigest()
def row(seed,t,ms=None):
 ms=ms or ["-7/8","-13/16","-3/4"]
 n=len(ms)
 mean=[[1/n,0],[0,1/n],[-1/n,0]]
 return dict(job="fixture",seed=seed,step=t,kind=a.KIND,roster_schema=a.SCHEMA,
             side=6,beta=8.,masses=ms,mass_roster_sha256=sig(ms),source_sites=[0,21,111,126],
             haar_probability=.015625,pure_sweeps=256,fraction=.5,proposal="wilson" if t else "initial",
             accepted=True,log_envelope=1000.,wilson_price=100.,trial_residual=1e-15,
             signed_weight=[1/n]*n,signed_channels=[[mean,mean,mean] for _ in range(n)])
def emit(rows):
 out=[]
 for r in rows:
  b=json.dumps(r,separators=(",",":")).encode("ascii")
  out.append(b+b" "+str(zlib.crc32(b)).encode("ascii"))
 return b"\n".join(out)+b"\n"
def rows(ms=None,steps=3):return [row(s,t,ms) for t in range(steps) for s in (920000,920001,920002,920003)]
class Cases(unittest.TestCase):
 def setUp(self):
  self.t=tempfile.TemporaryDirectory();self.p=Path(self.t.name)
  self.addCleanup(self.t.cleanup)
 def fi(self,label,data):
  p=self.p/label;p.write_bytes(data);return p
 def replay(self,r,first=1,last=2):
  return a.summarize(*a.load([self.fi("r",emit(r))]),first,last)
 def test_three_mass_native_margins(self):
  o=self.replay(rows())
  self.assertEqual(o['ordered_strata_pair_counts'],{'00':2,'01':4,'10':4,'11':2})
  self.assertEqual(len(o['mass_results']),3)
  self.assertEqual(o['seed_ids'],{'cold':[920000,920002],'hot':[920001,920003]})
  for m in o['mass_results']:
   for d in m['strata'].values():
    self.assertEqual((d['D'],d['B']),(1,1));self.assertGreater(d['Z'],0)
   self.assertTrue(m['comparison']['D']['same_nonzero_sign'])
  self.assertNotIn('confidence_interval',o)
 def test_five_masses_multi_archive_gzip(self):
  ms=["-7/8","-5/6","-13/16","-4/5","-3/4"]
  rr=rows(ms)
  f=[self.fi(str(k),gzip.compress(emit([r for r in rr if r["seed"]%2==k]))) for k in (0,1)]
  self.assertEqual(len(a.summarize(*a.load(f),1,2)['mass_results']),5)
 def test_law_mismatch(self):
  for key,v in [("beta",4),("fraction",.25),("pure_sweeps",64),
                ("source_sites",list(range(216))),("haar_probability",.25),("masses",["-9/10","-13/16","-3/4"])]:
   r=rows()
   for x in r:
    if x['seed']==920001:
     x[key]=v
     if key=="masses":x['mass_roster_sha256']=sig(v)
   with self.subTest(key=key),self.assertRaisesRegex(ValueError,"cross-law"):
    self.replay(r)
 def test_same_file_and_different_file_dup(self):
  r=rows();p=self.fi("r",emit(r))
  q=self.fi("other",emit(r))
  with self.assertRaisesRegex(ValueError,"duplicate seed across"):
   a.load([p,q])
  r.insert(1,copy.deepcopy(r[0]))
  with self.assertRaisesRegex(ValueError,"noncontiguous"):
   self.replay(r)
 def test_forged_roster_crc_shape_and_kind(self):
  for key,v,text in [("mass_roster_sha256","0"*64,"signature"),("kind","bounded_ward","live-shaped"),
    ("signed_weight",[.9],"shape"),("signed_channels",[],"shape"),("dry_run",True,"live-shaped")]:
   r=rows();r[0][key]=v
   with self.subTest(key=key),self.assertRaisesRegex(ValueError,text):
    self.replay(r)
  r=emit(rows()).replace(b'"seed":920000',b'"seed":930000',1)
  with self.assertRaisesRegex(ValueError,"CRC32"):
   a.load([self.fi("r",r)])
 def test_rejected_residence_no_mutation(self):
  r=rows();r[4]['accepted']=False;r[4]['trial_residual']=2e-15
  self.replay(r)
  r[4]['wilson_price']=101.
  with self.assertRaisesRegex(ValueError,"mutated retained state"):
   self.replay(r)
 def test_mark_schema_invalid_nan_and_envelope(self):
  for v in (float('nan'),True,1.1,.9):
   r=rows();r[0]["signed_weight"][0]=v
   with self.subTest(v=v),self.assertRaisesRegex(ValueError,"bounded|normalization"):
    self.replay(r)
 def test_valid_signed_zero_and_hot_cold_no_agreement(self):
  r=rows()
  for x in r:
   if x["seed"]%2:
    x["signed_weight"]=[-i for i in x["signed_weight"]]
    for p in x["signed_channels"]:
     for v in p:
      v[2]=[-i for i in v[2]]
  o=self.replay(r)
  for m in o['mass_results']:
   self.assertEqual(m['strata']['balanced']['Z'],0)
   self.assertIsNone(m['strata']['balanced']['B'])
   self.assertFalse(m['comparison']['B']['same_nonzero_sign'])
 def test_coverage_and_legacy_fail(self):
  with self.assertRaisesRegex(ValueError,"outside"):
   self.replay(rows(),last=3)
  with self.assertRaisesRegex(ValueError,">=2"):
   self.replay([r for r in rows() if r["seed"]!=920003])
  with self.assertRaisesRegex(ValueError,"3–64"):
   self.replay(rows(["-7/8","-3/4"]))
 def test_cli_outputs_json(self):
  p=self.fi("r",emit(rows()))
  with patch("sys.argv",["replay",str(p),"--first-step","1","--last-step","2"]),redirect_stdout(io.StringIO()) as out,redirect_stderr(io.StringIO()) as err:
   a.main()
  self.assertFalse(err.getvalue())
  j=json.loads(out.getvalue())
  self.assertEqual(j["mass_results"][0]["strata"]["balanced"]["D"],"1")
if __name__=="__main__":unittest.main(verbosity=2)

