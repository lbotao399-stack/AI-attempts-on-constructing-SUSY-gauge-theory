"""Certified complete fixed-b q integration for native shared-Wilson E07 cut."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
def unseal(p):
 p=Path(p)
 return json.loads(p.read_bytes()),sha256(p.read_bytes()).hexdigest()
deck,h=unseal('fifth-spin2-outer-q28.json')
assert h=='80420acf16276574bf2e1cb99d625bd16876dd32709eb3b486af62cd0581fdff'
ker,h=unseal('fifth-spin2-full-kernel.json')
assert h=='855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7'
def enc(r):return {'exact':list(map(str,r)),'display':list(map(float,r))}
def ep(x):return list(map(F,x['exact']))
def S(rs):return list(map(sum,zip(*list(rs))))
w=[]; tiers=[];hs=[]
for i in range(4):
 j,h=unseal(f'fifth-spin2-outer-q28-tier{i}-final.json')
 if i in (2,3):
  assert h=={2:'62f2ff62e87a046ac290c52510745da2ded46959b09bf83ccae1cafa203a148e',3:'21139973a27a799e007d2671d6828ceece3ea9edf2ddc3d0cf79e6eeb965a29f'}[i]
 assert j['status']==f'TRUE_OUTER_Q_TIER{i}_WEIGHTED_E07_PARTIAL_ONLY'
 assert j['b0']=='609/641' and j['total_q_rows']==7 and j['total_native_cells']==733824 and j['total_independent_direct60_comparisons']==252
 assert j['remaining_q_tiers']==[k for k in range(4)if k!=i]
 for a,b in zip(j['records'],deck['groups'][i]['rows']):
  assert a['node']==b['id'] and a['weight']['exact']==b['weight_exact'] and a['cells']==104832
  sname=f'fifth-spin2-outer-q28-tier{i}-q{a["node"]}-final.json'
  assert a['final_sha']==sha256(Path(sname).read_bytes()).hexdigest()
 tiers.append(j)
 hs.append(h)
 w.append(list(map(F,deck['groups'][i]['positive_weight_exact'])))
assert all(x[0]>0 for x in w)
names=('M0','M1','cut_weighted_low','cut_remaining','complete_degree60')
total={k:enc(S(ep(j['results'][k])for j in tiers))for k in names}
tail=F(ker['exact_degree60_raw_error_upper'])
q_weight=S(w)
per_tier_tail=S(ep(j['tier_true_kernel_bound'])for j in tiers)
lo,hi=ep(total['complete_degree60'])
cuterr=q_weight[1]*tail
assert [lo-cuterr,hi+cuterr]==per_tier_tail
print(json.dumps(dict(status='ACTUAL_COMPLETE_Q_FIXED_B_NATIVE_E07_NO_B_INTEGRATION',
 b0=deck['b0'],b=['609/641','0','200/641','0'],actual_all_q_nodes=28,actual_native_cells_per_new_tier=733824,
 actual_new_native_cells=1467648,actual_all_native_cells=2935296,actual_all_independent_direct60_comparisons=1008,
 certified_positive_adjusted_q_weight_sum=enc(q_weight),kernel_cut_and_term_total=total,
 true_kernel_tail_charge_display=float(cuterr),full_fixed_b_actual_true_kernel=enc(per_tier_tail),
 all_q_covered=True,real_outer_b_integral_not_evaluated=True,
 sign='negative'if per_tier_tail[1]<0 else 'positive'if per_tier_tail[0]>0 else 'undetermined',
 added_tiers=[0,1],added_true_kernel=enc(S(ep(j['tier_true_kernel_bound'])for j in tiers[:2])),
 per_tier_true_kernel=[j['tier_true_kernel_bound']for j in tiers],tier_sha256=hs,
 per_q_native_compute_seconds=[[r['seconds']for r in j['records']]for j in tiers])))
