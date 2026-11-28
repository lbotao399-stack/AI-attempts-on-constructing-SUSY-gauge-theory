"""Strict full-node merge for the minimal nested new endpoint. No marks invented."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
def rd(p,h=None):
 p=Path(p);d=p.read_bytes()
 assert h is None or sha256(d).hexdigest()==h
 return json.loads(d)
g=rd('fifth-spin2-highmass-gj6-cert.json','1fa5b057c91bf2f92e2197356ab8b0996bd9516557fe9975a374d883ddd95d21')
q=rd('fifth-spin2-highmass-gj6-q28.json','cbaeb399c662781f509d6e4bc2e7f2e9cc3ad53bed74bcd60cc1ce4d76f0085a')
assert g['b'][0]==q['b0']
def S(a):return list(map(sum,zip(*list(a))))
def M(a,b):
 r=[x*y for x in a for y in b];return [min(r),max(r)]
def mp(r):return list(map(F,r))
def B(a):return dict(exact=list(map(str,a)),display=list(map(float,a)))
p=rd('fifth-spin2-full-kernel.json','855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7')
tail=F(p['exact_degree60_raw_error_upper'])
w=[mp(z['physical_weight'])for z in g['nodes']]
assert len(w)==6 and all(t[0]>0 for t in w)
done=[];qws=[];tree=[]
for ti,a in enumerate(q['groups']):
 for x in a['rows']:
  idx=x['id'];name=f'fifth-spin2-highmass-gj6-t{ti}-q{idx}.jsonl'
  path=Path(name);r=[json.loads(z)for z in path.read_text().splitlines()];z=r.pop()
  assert z['status']=='NATIVE_ACTUAL_HIGHMASS_GJ6_42_W_RAW_Q' and z['first']==0 and z['last']==42
  assert z['shared_rh_bases']==936 and z['geometries']==39312 and z['control']
  assert [a['row']for a in r]==list(range(42))
  assert all(0<=a['inv_defect']<1/20 and 0<=a['det_defect']<2**-18 for a in r)
  ww=mp(x['weight_exact']);assert ww[0]>0
  rr=[mp(a['exact'])for a in r]
  pows=[M(u,[z/7 for z in S(rr[7*k:7*k+7])])for k,u in enumerate(w)]
  dd=M(ww,S(pows));done.append(dd);qws.append(ww)
  tree.append(dict(qidx=[ti,idx],sha=sha256(path.read_bytes()).hexdigest(),weighted=B(dd),regional_runtime_seconds=z['seconds']))
assert len(done)==28
lo,hi=S(done);err=tail*S(qws)[1]
print(json.dumps(dict(status='ACTUAL_COMPLETE_Q_FIXED_B_NATIVE_E07_NO_B_INTEGRATION',b=g['b'],
 actual_all_q_nodes=28,actual_native_cells=1100736,checked_direct60=1008,
 full_fixed_b_actual_true_kernel=B([lo-err,hi+err]),complete_degree60=B([lo,hi]),kernel_tail_display=float(err),tree=tree)))
