import argparse,json,re,hashlib
from pathlib import Path
from fractions import Fraction
from ising_interval import Orbit
def exact(x):
 if isinstance(x,str) and re.fullmatch(r'[+-]?[0-9]+/[0-9]+',x):return Fraction(x)
 if isinstance(x,list) and len(x)==2:return [exact(v) for v in x]
 if type(x) in (str,int):return x
 raise ValueError('literal fields require exact decimal/integer/fraction endpoints')
def main():
 a=argparse.ArgumentParser()
 a.add_argument('request')
 a.add_argument('--representative-file')
 b=a.parse_args()
 with open(b.request) as f:
  q=json.load(f,parse_float=lambda _: (_ for _ in ()).throw(ValueError('JSON binary float forbidden; quote decimals')))
 if q['schema']!='native_center_ising/v1' or q['law']!='original_Wilson_theta0':
  raise ValueError('off-model schema or original law')
 if not re.fullmatch(r'[a-f0-9]{64}',q['representative_sha256']):
  raise ValueError('missing representative digest (caller attestation)')
 if b.representative_file and hashlib.sha256(Path(b.representative_file).read_bytes()).hexdigest()!=q['representative_sha256']:
  raise ValueError('representative file digest mismatch')
 o=Orbit([exact(x) for x in q['H']],[exact(x) for x in q['J']],exact(q['beta_W']),
             q.get('precision',72),K=exact(q['K']))
 checks=[o.verify_energy(tuple(zip(range(o.N),v['sigmas'])),exact(v['Sg'])) for v in q['pinned_action_checks']]
 if not checks:raise ValueError('require at least one independently pinned action check')
 marks={k:[(S,exact(c)) for S,c in v] for k,v in q['marks'].items()}
 sets=q.get('selected_patterns')
 sets=None if sets is None else [tuple(zip(range(o.N),s)) for s in sets]
 out=o.payload(marks,q['representation'],sets,exact(q['pf']) if 'pf' in q else None)
 out['representative_sha256']=q['representative_sha256']
 out['running_scope']='interval action/mark evaluator; supplied source/mapping not audited by this CLI'
 out['pinned_action_predicted']=[v.wire() for v in checks]
 print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':main()
