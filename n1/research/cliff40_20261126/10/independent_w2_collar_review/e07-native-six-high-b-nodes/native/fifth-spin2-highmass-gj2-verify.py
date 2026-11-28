"""Strict actual high-mass-node 4 interval and positive outer quadrature term."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
def read(p,h=None):
 p=Path(p);b=p.read_bytes();e=sha256(b).hexdigest();assert h is None or h==e
 return json.loads(b),e
q,_=read('fifth-spin2-outer-b-highmass-deck.json','03cb01c40748980c43f8e72d0d3ce793883756f6b3e62d3d810dabe401e2dc08')
r=q['outer_nodes'][2]
k,_=read('fifth-spin2-full-kernel.json','855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7')
j,h=read('fifth-spin2-highmass-gj2-endpoint.json')
assert j['status']=='ACTUAL_COMPLETE_Q_FIXED_B_NATIVE_E07_NO_B_INTEGRATION' and j['b']==r['b_native']
assert j['actual_all_q_nodes']==28 and j['actual_native_cells']==1100736 and j['checked_direct60']==1008
assert [x['qidx']for x in j['tree']]==[[t,y]for t in range(4)for y in range(7)]
for a in j['tree']:
 t,y=a['qidx'];raw=Path(f'fifth-spin2-highmass-gj2-t{t}-q{y}.jsonl')
 assert a['sha']==sha256(raw.read_bytes()).hexdigest()
def enc(x):return dict(exact=list(map(str,x)),display=list(map(float,x)))
def prod(x,y):z=[a*b for a in x for b in y];return [min(z),max(z)]
a=list(map(F,j['complete_degree60']['exact']));g=list(map(F,j['full_fixed_b_actual_true_kernel']['exact']))
t=F(r['raw_G60_transfer_error']);e=F(k['exact_degree60_raw_error_upper'])
true=[a[0]-e-t,a[1]+e+t]
w=list(map(F,r['positive_physical_weight_exact']));assert w[0]>0
print(json.dumps(dict(status='ACTUAL_HIGH_MASS_I2_SIGNED_SOURCE_QUADRATURE_TERM_ONLY',i=2,native_b=r['b_native'],b0_display=r['b0_native_display'],
 exact_w42_and_q28_used=True,actual_native_cells=1100736,actual_independent_direct60=1008,native_endpoint_sha=h,
 native_full_fixed_b_cutoff=enc(a),native_full_fixed_b_true=enc(g),actual_positive_high_band_weight=enc(w),
 native_cutoff_weighted_outer_term=enc(prod(w,a)),true_at_exact_gauss_node_weighted_term=enc(prod(w,true)),
 norm_weight_fraction_of_full_high_band_display=float((sum(w)/2)/(sum(map(F,q['weight_mass_exact']))/2)),
 whole_band_analytic_error_not_applied_to_partial=True,other_nine_b_nodes_unmeasured_here=True,real_high_band_sign_unknown=True)))
