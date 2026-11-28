"""Fail-closed exact complete new endpoint merger; no data expected until CPU approved."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
def sha(p):return sha256(Path(p).read_bytes()).hexdigest()
d=json.loads(Path('fifth-spin2-outer-b-secant-prepare.json').read_text())
assert d['status']=='ONE_NONLOCAL_E07_ENDPOINT_PREPARED_NOT_EXECUTED'
p=Path('fifth-spin2-secantB-q28.json')
assert d['exact_q_receiver_SHA']==sha(p)
q=json.loads(p.read_text());b=d['b']
assert q['b0']==b[0]
def plus(ints):return list(map(sum,zip(*list(ints))))
def mul(a,b):
 v=[x*y for x in a for y in b];return [min(v),max(v)]
def enc(v):return dict(exact=list(map(str,v)),display=list(map(float,v)))
out=[];weights=[]
for tier,g in enumerate(q['groups']):
 for r in g['rows']:
  node=r['id']
  j=json.loads(Path(f'fifth-spin2-secantB-t{tier}-q{node}-final.json').read_text())
  assert j['actual_geometries']==104832 and j['rows']==112 and j['independent_direct60_comparisons']==36
  s=f'fifth-spin2-secantB-t{tier}-q{node}-raw.jsonl'
  assert list(j['shards'])==[s] and j['shards'][s]['sha']==sha(s)
  w=list(map(F,r['weight_exact'])); assert w[0]>0
  weights.append(w);out.append(mul(w,list(map(F,j['complete_degree60']['exact']))))
assert len(out)==28
p=Path('fifth-spin2-full-kernel.json')
assert sha(p)=='855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7'
tail=F(json.loads(p.read_text())['exact_degree60_raw_error_upper'])*plus(weights)[1]
lo,hi=plus(out)
print(json.dumps(dict(status='ACTUAL_COMPLETE_Q_FIXED_B_NATIVE_E07_NO_B_INTEGRATION',b=b,
 actual_all_q_nodes=28,actual_native_cells=2935296,checked_native_controls=1008,
 cutoff=enc([lo,hi]),full_fixed_b_actual_true_kernel=enc([lo-tail,hi+tail]),analytic_tail_display=float(tail))))
