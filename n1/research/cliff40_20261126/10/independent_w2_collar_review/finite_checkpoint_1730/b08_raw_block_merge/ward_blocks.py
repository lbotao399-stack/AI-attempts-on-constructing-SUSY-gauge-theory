"""Offline custody-pinned B08 direct-v2 reducer; not sampling/CI or qualification promotion."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from collections import defaultdict
import io,json,re
from raw_ward_estimator import DECKS,MARKS, finish,pt, fields
RUNNER='207321d9c63633f4b9a9c39f0d298fd3091f98e0078a39fde21f9b94ebb6beb4'
def H(x):return sha256(x).hexdigest()
def need(x,msg):
 if not x:raise ValueError(msg)
def pin(x):return type(x) is str and re.fullmatch('[0-9a-f]{64}',x)
def init(path,native):
 path=Path(path)
 need(H(path.read_bytes())==RUNNER,'wrong deployed runner')
 s=spec_from_file_location('pinned_b08_direct_target',path);v=module_from_spec(s);s.loader.exec_module(v)
 return v,v.manifest(Path(native))
def verified_runs(v,m,ledger_bytes,trusted_ledger_sha,artifacts,*,fixture_only=False):
 # trusted_ledger_sha must arrive independently of both untrusted ledger and result byte stream.
 need(pin(trusted_ledger_sha) and H(ledger_bytes)==trusted_ledger_sha,'untrusted custody ledger')
 L=json.loads(ledger_bytes,object_pairs_hook=v.strict_pairs)
 fields(L,('schema','purpose','manifest_sha256','runs'))
 need(L['schema']=='B08-result-custody-v1' and L['purpose']==('fixture-only' if fixture_only else 'authorized-full-production'),
      'wrong custody purpose')
 mh=H(v.enc(m)); need(L['manifest_sha256']==mh,'wrong ledger manifest')
 need(type(L['runs']) is list and L['runs'],'empty trusted roster')
 expected={}; jobs=set(); launch=set(); known=set()
 for e in L['runs']:
  fields(e,('mass_exact','seed','job','execution_id','launch_grant_sha256','result_sha256','receipt_kind'))
  need(e['receipt_kind']=='full-direct-v2' and pin(e['launch_grant_sha256']) and pin(e['result_sha256']),
       'old corner, qualification or missing trusted result pin')
  job,x=e['job'],e['execution_id']
  need(all(type(a) is str and a for a in (job,x)) and job not in jobs and x not in launch,'reused job/execution')
  k=e['mass_exact'],e['seed']; need(type(e['seed']) is int and k not in expected,'reused mass/seed')
  need(e['result_sha256'] not in known,'reused artifact checksum')
  tag=v.bind(*k,job,m)
  jobs.add(job);launch.add(x);known.add(e['result_sha256'])
  expected[k]=(e,tag)
 need(set(artifacts)<=launch,'unbound result artifact')
 blocks={}
 C=Q(m['clip']); eps=Q(1,512) # 32 serial binary64 sums of |x|<=C have <0.002 absolute roundoff.
 # Strictly verify the conservative binary64 sub-sum slack (no drop of residence).
 need(32**2 * C / (2**53-32) < eps,'roundoff bound invalid')
 for (mass,seed),(e,tag) in expected.items():
  data=artifacts.get(e['execution_id'])
  if data is None:continue
  need(type(data) is bytes and H(data)==e['result_sha256'],'result bytes mismatch')
  v.verify(io.BytesIO(data),tag,m)
  for line in data.splitlines():
   row=json.loads(line.rsplit(b' ',1)[0],object_pairs_hook=v.strict_pairs)
   common=set(tag)|{'kind','step','current'}
   if row['kind']=='start':
    fields(row,common); continue
   fields(row,common|{'retained','accepted','negative','min_trial_pivot','max_trial_residual',
                   'sum_abs_clipped','sum_signed_clipped','clip_hits'})
   n=row['retained']; s=row['negative']; a=row['accepted']
   A=tuple(map(Q,v.flat(row['sum_abs_clipped']))); S=tuple(map(Q,v.flat(row['sum_signed_clipped'])))
   need(all(abs((x+y)/2)<=(n-s)*C+eps and abs((x-y)/2)<=s*C+eps for x,y in zip(A,S)),
        'mark sums contradict positive/negative residence')
   k=(mh,mass,tuple(tag['mass_binary64_ratio']),seed,e['execution_id'],row['step']-n+1,row['step'])
   need(k not in blocks,'duplicate block')
   blocks[k]=(n,s,a,A,S,tuple(v.flat(row['clip_hits'])))
 return blocks
def merge(m,sets):
 allb={}
 for bb in sets:
  need(not (allb.keys() & bb.keys()),'overlapping snapshot blocks')
  allb.update(bb)
 grouped=defaultdict(list); chainid={}; execution_roster={}; steps=defaultdict(set)
 mh=H(json.dumps(m,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
 for k,b in allb.items():
  h,mass,deploy,seed,e,l,r=k
  need(h==mh and mass in m['roster'] and seed in m['roster'][mass] and list(deploy)==m['mass_binary64_ratio'][mass],
       'protocol/manifest/actual mass mismatch')
  chain=(mass,seed)
  need(chainid.setdefault(chain,e)==e and execution_roster.setdefault(e,chain)==chain,'alternative or duplicated launch identity')
  stride=m['stride']; burn=m['target_burn']
  need(b[0]==stride and l==r-stride+1 and burn<l and r<=burn+m['keep'] and (r-burn)%stride==0,
       'residence interval outside preregistered block schedule')
  need(r not in steps[chain],'double residence')
  steps[chain].add(r);grouped[mass].append(b)
 reports={}
 for mass,roster in m['roster'].items():
  rows=grouped[mass];n=sum(b[0] for b in rows); neg=sum(b[1] for b in rows); k=sum(b[2] for b in rows)
  sums=[sum((b[4][i] for b in rows),Q(0)) for i in range(18)]
  chi={d:{name:pt(sums[6*j+i]/n) for i,name in enumerate(MARKS)} for j,d in enumerate(DECKS)} if n else None
  reports[mass]=dict(deployed_ratio=m['mass_binary64_ratio'][mass],kept=n,negative=neg,mh_accepted=k,
   signed_resident_sum=n-2*neg,preregistered_budget=len(roster)*m['keep'],
   complete_seed_count=sum(len(steps[(mass,s)])==m['keep']//m['stride'] for s in roster),
   clipped_empirical=finish(pt(Q(n-2*neg,n)),chi,'posted clipped binary64 sums only; no CI, burn, unclipped or ensemble claim') if n else None)
 return dict(masses=reports,all_retention_budget_complete=all(r['kept']==r['preregistered_budget'] for r in reports.values()),
             inferential_acceptance=False)

def merge_custodied(v,m,ledger_bytes,trusted_ledger_sha,snapshots,*,fixture_only=False):
 """Only accept raw result bytes pinned by one independent custody ledger, never summaries."""
 seen={}; result=[]
 for snap in snapshots:
  need(type(snap) is dict,'snapshot must map trusted execution ID to full native bytes')
  need(not (seen.keys() & snap.keys()),'repeated execution across snapshots')
  seen.update(snap)
  result.append(verified_runs(v,m,ledger_bytes,trusted_ledger_sha,snap,fixture_only=fixture_only))
 if not result:result.append(verified_runs(v,m,ledger_bytes,trusted_ledger_sha,{},fixture_only=fixture_only))
 out=merge(m,result)
 out['verified_ledger_sha256']=trusted_ledger_sha
 out['custody_scope']='synthetic verification fixture' if fixture_only else 'externally custody-pinned native bytes'
 out['rounding']='exact sums of posted values; no native factor certification'
 return out
