from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-spin2-mixed-qs-moment.py')
assert sha256(p.read_bytes()).hexdigest()=='555f7d78bdaacd85707fd3908ff3da824db4e2245102ee4e1d811e70b4f23a31'
src=p.read_text()
assert src.count('DS=split(1,sv)')==1
# Same genuine transformed w variable, different actual temporal port. Uninserted s
# supplies exact central tilt40 second moment by right multiplication.
t=src[:src.rindex("p=Path('fifth-spin2-first-sw-moments.json')")].replace('DS=split(1,sv)','DS=split(3,sv)')
exec(compile(t,str(p),'exec'),globals())
QW=sm
p=Path('fifth-spin2-mixed-qs-moment.json')
assert sha256(p.read_bytes()).hexdigest()=='75fd04e96e6035f1c9719ee124b813011f09a562432fe7cd471d63bb9bfc90cc'
D=json.loads(p.read_text());QS=DI(*map(F,D['full_qsw_k0_mixed_qs_exact']))
p=Path('fifth-spin2-first-sw-moments.json')
assert sha256(p.read_bytes()).hexdigest()=='0beb3fd97c3623f55ce379dd00a4396fb7892281ec006b3393e2d6bc1952275c'
F1=DI(*map(F,json.loads(p.read_text())['full_qsw_k0_all_first_q_s_w_sum_exact']))
p=Path('fifth-spin2-second-q-moment.json')
assert sha256(p.read_bytes()).hexdigest()=='c365af6c534353cfddb92f8de1aac8ed2fd54c0a447b21062c10f77fbc725dc2'
Q2=DI(*map(F,json.loads(p.read_text())['full_qsw_k0_native_second_q_moment_exact']))
out=F1+Q2+QS+QW
assert out.h<0
print(json.dumps(dict(status='NATIVE_TRUE_MIXED_Q_W_KINETIC_COMPLETE_SPATIAL_K0',
 physical_r_h_base_factors=ct,exact_polar_cos_qw_nodes=3,reused_native_mixed_cell_groups=ct*3,
 component_labels=['qS_wS_fc','qS_wA_fe','qA_wS_ff','qA_wS_ee','qA_wS_cc','qA_wA_ec'],
 native_mixed_qw_6_components_display=list(map(fl,total)),native_mixed_qw_6_components_exact=list(map(intv,total)),
 full_qsw_k0_mixed_qw_exact=intv(QW),full_qsw_k0_mixed_qw_display=fl(QW),
 mixed_qw_over_previous_mixed_qs_display=fl(QW.div(QS)),
 full_degree1_plus_q2_qs_qw_exact=intv(out),full_degree1_plus_q2_qs_qw_display=fl(out),
 missing_degree2=['s^2','w^2','s*w'],higher_order_unknown=True,
 required_positive_remainder_for_cancellation_gt_exact=str(-out.h))))
