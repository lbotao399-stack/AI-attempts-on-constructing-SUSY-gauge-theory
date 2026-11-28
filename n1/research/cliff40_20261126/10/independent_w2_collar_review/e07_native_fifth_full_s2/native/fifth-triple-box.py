import json
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
p=Path('fifth-full-mark-triples.jsonl')
assert sha256(p.read_bytes()).hexdigest()=='330a123fa8b7073c298b81b69d1c022658ed3981b5093a4c165d182568902762'
A=[json.loads(z) for z in p.read_text().splitlines()]
for a in A:
 i=a['original_bank_idx']
 l,h=map(F,a['full_conditional_r_h_marked_raw_exact']);d,e=map(F,a['full_conditional_r_h_unmarked_exact'])
 assert (l>0 or h<0) and d>0
 margin=min(abs(l),abs(h))
 for k in range(32,70):
  eps=F(1,2**k)
  R=(144+18*342)*eps
  G=57**2*6*eps
  # B0/B3 original source norms <7, no dependence on h. Shift q,s,w only.
  # B3 at t3 truly unmodified; generic clover variation B0<=720eps.
  delta=(7*7*G+7*57*720*eps)/216
  M=F(49*57,216)
  loss=e*(M*R+delta)/(1-R)
  if loss<margin/2:break
 else:raise ArithmeticError()
 N=l-loss,h+loss
 Z=d*(1-R),e/(1-R)
 result=[a/b for a in N for b in Z]
 assert N[0]>0 or N[1]<0
 print(json.dumps(dict(status='ACTUAL_Q_S_W_AMBIENT_HAAR_CYLINDER_FULL_H_AND_R_NO_TOTAL_SIGN',case=i,
 all_three_q_s_w_chord=str(eps),actual_q_s_w_haar_volume_lower_exact=str((eps**3/48)**3),
 original_full_h_r_true_normalized_interval_display=[float(min(result)),float(max(result))],noncentral_h_and_r_both_integrated=True,
 conditional_old_D_norm_display=[float(d),float(e)],raw_perturbation_loss_display=float(loss),remaining_outside_fixed_centre_and_total_sign_unresolved=True)))
