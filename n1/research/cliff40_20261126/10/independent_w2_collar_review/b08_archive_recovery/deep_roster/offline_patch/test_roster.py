import importlib.util,io,json,os,sys,types,unittest
from contextlib import redirect_stdout,redirect_stderr
from pathlib import Path
from unittest.mock import patch
import numpy as np

def forbid(*args,**kwargs):
 raise AssertionError("dry run invoked a forbidden scientific operation")
ROOT=Path(__file__).resolve().parent
def import_frozen(name,file):
 spec=importlib.util.spec_from_file_location(name,ROOT/file)
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def module(name,**kw):
 m=types.ModuleType(name);m.__dict__.update(kw);return m
def track(m,opts):
 with patch.dict(os.environ,{"SLURM_JOB_ID":"fixture","SLURM_PROCID":"0"}):
  with redirect_stdout(io.StringIO()) as f,redirect_stderr(io.StringIO()):
   m.main(opts)
 return json.loads(f.getvalue())
deps=dict(markov=module("markov",emit=forbid),ward_sample=module("ward_sample",measure=forbid),
          wilson_gauge=module("wilson_gauge",geometry=forbid,initial=forbid,sweep=forbid))
with patch.dict(sys.modules,deps):
 new=import_frozen("new","bounded_ward.py")
 old=import_frozen("old","bounded_ward.orig.py")

common=['--seed','920000','--steps','1']
class Verify(unittest.TestCase):
 def dry(self,*args):
  with patch.object(np.random,"default_rng",side_effect=forbid):
   return track(new,common+['--dry-run',*args])
 def test_deep_dry(self):
  x=self.dry('--masses=-7/8,-13/16,-3/4')
  self.assertEqual(x['masses'],['-7/8','-13/16','-3/4'])
  self.assertEqual(x['source_sites'],[0,21,111,126]);self.assertEqual(x['seed'],920000)
  self.assertEqual(x['kind'],'bounded_ward_explicit'); self.assertEqual(len(x['mass_roster_sha256']),64)
 def test_legacy_config(self):
  x=self.dry('--center=-1/5184')
  self.assertEqual(x['masses'],['-1/2592','-1/5184','0']); self.assertEqual(x['kind'],'bounded_ward')
  self.assertNotIn('mass_roster_sha256',x)
 def test_full_origins(self):
  self.assertEqual(self.dry('--all-origins','--masses=-7/8,-3/4')['source_sites'],list(range(216)))
 def test_equivalent_canonical_spellings(self):
  x=self.dry('--masses=-7/8,-13/16,-3/4')
  y=self.dry('--masses=-14/16,-26/32,-6/8')
  self.assertEqual(x,y)
 def test_reject_bad_config(self):
  for args in [[],['--masses=-1/2,-3/4'],['--masses=-1/2,-2/4'],['--masses=-1/2'],
                ['--masses=-1/2,1/0'], ['--masses=-1/2,nan'],['--center=0','--masses=-1/2,0'],
                ['--masses=-1/2,-0.49999999999999999999999999999'], ['--masses='+','.join(map(str,range(65)))]]:
   with self.subTest(args=args):
    with self.assertRaises(SystemExit) as e:self.dry(*args)
    self.assertEqual(e.exception.code,2)
 def test_golden_legacy_serialization(self):
  args=common+['--center=-1/5184','--warmup','0']
  out=[]
  # Fixture performs neither a real solve nor random draw, gauge initialization or sweep.
  for m in (old,new):
   buf=[]
   with patch.dict(os.environ,{'SLURM_JOB_ID':'fixture','SLURM_PROCID':'0'}),patch.object(np.random,'default_rng',lambda n:types.SimpleNamespace(random=lambda:.9)),patch.multiple(m,emit=buf.append,observation=lambda *a,**k:(0.,np.arange(57).reshape(3,19)/100.,2.,0.),geometry=lambda n:object(),initial=lambda *x,**k:np.zeros(1),sweep=lambda *x,**k:None):
    if m is new:m.main(args)
    else:
     with patch.object(sys,'argv',['original',*args]):m.main()
   out.append(json.dumps(buf,separators=(',',':')))
  self.assertEqual(*out)
 def test_pack_nonsquare_roster(self):
  entries=[dict(log_abs_pf=10000+i,sign=(-1)**i,channels=np.full((3,3,2),i+1.)) for i in range(5)]
  lg,out=new.reweight(entries)
  packed=new.pack_signed_marks(out,5)
  self.assertEqual(np.shape(packed['signed_channels']),(5,3,3,2));self.assertEqual(np.shape(packed['signed_weight']),(5,))
  self.assertEqual(np.sign(out[:,0]).tolist(),[1,-1,1,-1,1]);self.assertLessEqual(np.max(abs(out)),1)
  expected=np.exp(np.arange(5))*np.arange(1,6)
  self.assertAlmostEqual(lg,10000+np.log(sum(expected)),12)
  np.testing.assert_allclose(out[:,0], (-1.)**np.arange(5)*np.exp(np.arange(5))/sum(expected))
  with self.assertRaises(ArithmeticError):new.pack_signed_marks(out,3)
  with self.assertRaises(ValueError):new.reweight([dict(entries[0],channels=np.zeros(18))])
if __name__=='__main__':unittest.main(verbosity=2)

