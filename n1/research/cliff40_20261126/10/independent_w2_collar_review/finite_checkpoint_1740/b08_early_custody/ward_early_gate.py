"""Offline direct-v2/qualification evidence router: distinct authentication and semantics."""
import io,json
from fractions import Fraction as Q
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from ward_blocks import H,pin,need,verified_runs,merge
from raw_ward_estimator import fields,finish,DECKS,MARKS
QUAL='43a4990dbdeb8490224caba5641846c399200fab7c4fdae6ad5dba241bcf4e44'
CONF='82457ec4d99f7f5b134b9600282fd1f94d6f51ee947ac45b89f0258e24778164'
def module(path,digest,name):
 p=Path(path);need(H(p.read_bytes())==digest,'upstream verifier sha mismatch')
 s=spec_from_file_location(name,p);m=module_from_spec(s);s.loader.exec_module(m);return m
def object_at(v,raw,digest):
 need(type(raw) is bytes and pin(digest) and H(raw)==digest,'independent digest mismatch')
 return json.loads(raw,object_pairs_hook=v.strict_pairs)
def release(v,m,raw,expected_digest,phase,fixture=False):
 r=object_at(v,raw,expected_digest)
 fields(r,('schema','phase','purpose','runner','manifest_sha256','runtime_sha256','preregistered_plan_sha256'))
 need(r['schema']=='B08-release-v1' and r['phase']==phase and r['purpose']==('fixture-only' if fixture else 'authorized'),
      'release purpose/phase mismatch')
 need(r['runner']==(QUAL if phase=='qualification' else m['runner_sha256']) and r['manifest_sha256']==H(v.enc(m))
      and pin(r['runtime_sha256']) and pin(r['preregistered_plan_sha256']),'release manifest mismatch')
 return r
def qualification(v,m,qpath,native,release_bytes,release_pin,custody,custody_pin,result,*,fixture=False):
 qmod=module(qpath,QUAL,'pinned_qual')
 release(v,m,release_bytes,release_pin,'qualification',fixture)
 e=object_at(v,custody,custody_pin)
 fields(e,('release_sha256','mass_exact','seed','job','execution_id','launch_grant_sha256','result_sha256'))
 need(e['release_sha256']==release_pin and all(pin(e[k]) for k in ('launch_grant_sha256','result_sha256'))
      and type(e['execution_id']) is str and bool(e['execution_id']),'wrong approved qualification launch')
 where={'0':731002,'-1/82944':731258,'-1/41472':731514}
 need(where.get(e['mass_exact'])==e['seed'] and type(e['seed']) is int and
      type(e['job']) is str and bool(e['job']),'wrong preregistered qualification lane')
 need(type(result) is bytes and H(result)==e['result_sha256'],'qualification artifact bytes mismatch')
 mm,tag,p=qmod.identity(v,Path(native),e['mass_exact'],e['seed'],e['job'])
 need(mm==m,'qualification cross-manifest')
 q=qmod.verify(v,io.BytesIO(result),m,tag)
 # Qualification parser verifies schedule/counts; enforce exact fields to reject
 # invented CI, direct-v2 promotions or extra receipt identities at syntax cut.
 for line in result.splitlines():
  row=json.loads(line.rsplit(b' ',1)[0],object_pairs_hook=v.strict_pairs)
  allowed=set(tag)|{'kind','step','observed_steps','current'}
  if row['kind']!='start':allowed|={'accepted','negative','max_trial_residual','min_trial_pivot'}
  if row['kind']=='qualification_batch':allowed|={'sum_abs_clipped','sum_signed_clipped','clip_hits'}
  fields(row,allowed)
 return dict(execution_health='PASS',fixture=fixture,production_kept=0,eligible_for_inference=False,
             confidence='NOT_APPLICABLE',qualification=q)
def full(v,m,cpath,release_bytes,release_pin,custody,custody_pin,result_sets,*,fixture=False,tapes=None,tapes_pin=None):
 cmod=module(cpath,CONF,'pinned_conf')
 release(v,m,release_bytes,release_pin,'full',fixture)
 wrapper=object_at(v,custody,custody_pin)
 fields(wrapper,('release_sha256','v2_ledger'))
 need(wrapper['release_sha256']==release_pin,'cross-release v2 results')
 levels=[]
 for s in result_sets or [{}]:
  ledger=v.enc(wrapper['v2_ledger'])
  # Inner ledger bytes are authenticated by enclosing independently pinned custody.
  levels.append(verified_runs(v,m,ledger,H(ledger),s,fixture_only=fixture))
 ans=merge(m,levels)
 ans['confidence']='BLOCKED: full preregistered retention and authentic independent tape/bias evidence required'
 ans['stationary_ward']=None
 if fixture or not ans['all_retention_budget_complete'] or tapes is None:return ans
 e=object_at(v,tapes,tapes_pin)
 fields(e,('release_sha256','custody_sha256','independence_proof_sha256','bias_proof_sha256','ledgers'))
 need(e['release_sha256']==release_pin and e['custody_sha256']==custody_pin and pin(e['independence_proof_sha256'])
      and pin(e['bias_proof_sha256']),'confidence attestations not bound to this execution')
 fields(e['ledgers'],m['roster'])
 out={}; tape_used=set()
 b_all={k:b for s in levels for k,b in s.items()}
 for mass,roster in m['roster'].items():
  row=e['ledgers'][mass]
  fields(row,('length','tape_sha256','signed_mark_bias','orientation_bias'))
  need(type(row['length']) is int and row['length']==m['keep'],'wrong tape residence budget')
  fields(row['tape_sha256'],map(str,roster))
  ds=tuple(row['tape_sha256'][str(seed)] for seed in roster)
  need(all(pin(x) for x in ds) and len(set(ds))==len(ds),'non-independent tape reuse')
  need(not (tape_used&set(ds)),'cross-mass tape reuse'); tape_used.update(ds)
  fields(row['signed_mark_bias'],DECKS)
  for d in DECKS:fields(row['signed_mark_bias'][d],MARKS)
  need(all(type(x) in (int,str) and Q(x)>=0 for x in [row['orientation_bias']]+[row['signed_mark_bias'][d][k] for d in DECKS for k in MARKS]),'missing independently certified nonnegative exact total bias')
  arith=Q(1,512*m['stride'])
  byseed={s:[b for k,b in b_all.items() if k[1]==mass and k[3]==s] for s in roster}
  sc=[Q(sum(b[0]-2*b[1] for b in byseed[s]),m['keep']) for s in roster]
  oz=(1,1) if mass=='0' else cmod.interval(sc,1,111,Q(1,20),bias=row['orientation_bias'])['stationary']
  # Literal original sign proof remains separate; do not override nonzero-mass confidence
  # with an estimated +1 or empirical sign mean.
  oz=(max(-1,oz[0]),min(1,oz[1]))
  h={}
  for j,d in enumerate(DECKS):
   h[d]={}
   for i,k in enumerate(MARKS):
    cs=[sum((b[4][6*j+i] for b in byseed[s]),Q(0))/m['keep'] for s in roster]
    h[d][k]=cmod.interval(cs,int(m['clip']),111,Q(1,20),bias=row['signed_mark_bias'][d][k],arith=arith)['stationary']
  out[mass]=finish(oz if oz[0]>0 else (0,max(0,oz[1])),h,'conditional on authenticated independent tapes and deterministic per-channel total bias')
  out[mass]['signed_orientation_interval']=oz
 ans['confidence']='CONDITIONAL_BOXES_ONLY';ans['stationary_ward']=out
 return ans
