"""Six actual E07 high-band quadrature terms; signed limited scope."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
def rd(p,h=None):
 x=Path(p).read_bytes();s=sha256(x).hexdigest();assert h is None or h==s
 return json.loads(x),s
def E(j,k):return list(map(F,j[k]['exact']))
def enc(x):return {'exact':list(map(str,x)),'display':list(map(float,x))}
def sumint(a):return list(map(sum,zip(*list(a))))
d,_=rd('fifth-spin2-outer-b-highmass-deck.json','03cb01c40748980c43f8e72d0d3ce793883756f6b3e62d3d810dabe401e2dc08')
seen={};rec=[];hs={}
for i in (2,3,4,5,6,7):
 j,h=rd(f'fifth-spin2-highmass-gj{i}-verified.json')
 assert j['status']==f'ACTUAL_HIGH_MASS_I{i}_SIGNED_SOURCE_QUADRATURE_TERM_ONLY'
 assert j['native_b']==d['outer_nodes'][i]['b_native'] and j['actual_independent_direct60']==1008 and j['actual_native_cells']==1100736
 seen[i]=j;hs[i]=h
 rec.append(dict(i=i,true_conditional=j['native_full_fixed_b_true']['display'],gauss_weight=j['actual_positive_high_band_weight']['display'],true_term=j['true_at_exact_gauss_node_weighted_term']['display']))
cut=sumint(E(j,'native_cutoff_weighted_outer_term')for j in seen.values())
true=sumint(E(j,'true_at_exact_gauss_node_weighted_term')for j in seen.values())
w=sumint(E(j,'actual_positive_high_band_weight')for j in seen.values())
c=sumint(list(map(F,x['positive_physical_weight_exact']))for x in d['outer_nodes']if x['i']not in seen)
err=F(d['uniform_signed_abs_addon_exact']);need=max(F(0),-cut[1]-err)
def sign(r):return 1 if r[0]>0 else -1 if r[1]<0 else 0
roots=[]
for i,k in zip(seen,list(seen)[1:]):
 if sign(E(seen[i],'native_full_fixed_b_true'))*sign(E(seen[k],'native_full_fixed_b_true'))==-1:
  roots.append([seen[k]['native_b'][0],seen[i]['native_b'][0]])
print(json.dumps(dict(status='SIX_ORIGINAL_NATIVE_HIGH_B_TERMS_NOT_COMPLETE_BAND',measured_indices=list(seen),actual_record=rec,unmeasured_indices=[i for i in range(10)if i not in seen],
 exact_measured_cutoff_terms=enc(cut),true_measured_gauss_terms=enc(true),actual_measured_weight=enc(w),unmeasured_joint_quadrature_weight=enc(c),
 measured_relative_high_band_weight_display=float(sum(w)/sum(map(F,d['weight_mass_exact']))),
 lower_omitted_cutoff_for_nonnegative_band_display=float(need),if_positive_omitted_average_needed_display=float(need/c[1]),
 full_high_band_sign_unknown=True,opposite_native_fixed_b_sign_root_brackets=roots,receipt_sha256=hs,
 total_actual_native_cells=6604416,total_independent_native_controls=6048)))
