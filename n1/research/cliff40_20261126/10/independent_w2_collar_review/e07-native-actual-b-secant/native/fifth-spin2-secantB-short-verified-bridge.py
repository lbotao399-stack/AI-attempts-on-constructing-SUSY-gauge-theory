"""Use actual complete cutoff anchors and one common true-kernel tail in the physical bridge."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
def r(p,h=None):
 p=Path(p);d=p.read_bytes()
 assert h is None or sha256(d).hexdigest()==h
 return json.loads(d),sha256(d).hexdigest()
p,_=r('fifth-spin2-outer-b-signed-secant.json','9e5f64d655976d7d5a60c8e5f7a42a1e5934c12d024ab911f135a5c281a1b6b4')
a,ha=r('fifth-spin2-outer-q28-complete.json','4586b2716b5c7e2ff89da7cf4b950127960c0d8a92d1f3406ec6d184d5c28f92')
x,hx=r('fifth-spin2-secantB-short-endpoint.json')
assert x['status']=='ACTUAL_COMPLETE_Q_FIXED_B_NATIVE_E07_NO_B_INTEGRATION' and x['b']==p['target_endpoint_b']
assert x['actual_all_q_nodes']==28 and x['actual_native_cells']==1100736 and x['checked_direct60']==1008
assert [a['qidx']for a in x['tree']]==[[i,k]for i in range(4)for k in range(7)]
for z in x['tree']:
 i,j=z['qidx'];p0=Path(f'fifth-spin2-secantB-short-t{i}-q{j}.jsonl')
 assert z['sha']==sha256(p0.read_bytes()).hexdigest()
s,_=r('fifth-spin2-full-kernel.json','855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7')
tail=F(s['exact_degree60_raw_error_upper'])
A=list(map(F,a['kernel_cut_and_term_total']['complete_degree60']['exact']))
X=list(map(F,x['complete_degree60']['exact']))
assert all(l<=h for l,h in [A,X])
u=F(p['target_u_exact']);d=F(4,25)-u;B=F(p['absolute_second_angular_derivative_upper_exact'])
span=2*d/(1+u*u)
assert 0<span<=F(p['angle_span_upper'])
K=B*span*span/2
def mx(a,b):
 l=min(F(1),max(F(0),(b-a+K)/(2*K)))
 return (1-l)*a+l*b+K*l*(1-l),l
hi,loc=mx(A[1],X[1])
neg,_=mx(-A[0],-X[0])
true=[-neg-tail,hi+tail]
def pack(v):return dict(exact=list(map(str,v)),display=list(map(float,v)))
bmass=list(map(F,p['reference_b_mass']))
a0=[true[0]*bmass[0],true[0]*bmass[1],true[1]*bmass[0],true[1]*bmass[1]]
whole=[min(a0),max(a0)]
print(json.dumps(dict(status='VERIFIED_ACTUAL_E07_MOVING_Q_SECANT_NO_FULL_B_INTEGRAL',
 anchor_sha=ha,actual_new_endpoint_sha=hx,anchor_cut_interval=pack(A),endpoint_cut_interval=pack(X),
 b0_interval=pack(list(map(F,p['true_b0_band_exact']))),
 true_kernel_band_enclosure=pack(true),certified_strict_negative_band=true[1]<0,
 interpolation_error_cap_display=float(K/4),common_tail_display=float(tail),worst_upper_lambda_display=float(loc),
 true_reference_b_mass=pack(bmass),true_signed_band_weighted_contribution=pack(whole),actual_q_w_rh_cells=1100736,
 checked_native_independent_controls=1008,full_b_sign_unknown=True)))
