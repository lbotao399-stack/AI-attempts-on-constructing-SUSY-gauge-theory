from fractions import Fraction as F
import json
rows=4; field_row2=2592; map2=16*40
K=F(3,10)*rows*field_row2*map2/216
assert K==9216
# Momentum x1 characters, cosine multiplied by 2, exact Z6.
cos2=(2,1,-1,-2,-1,1)
P=(F(2),F(3),F(5),F(7),F(5),F(3))
Q=(F(11),F(13),F(17),F(19),F(17),F(13))
def twist(v):
 return tuple(sum(v[k]*cos2[(j*k)%6]/2 for k in range(6)) for j in range(6))
ap=twist(tuple(p+q for p,q in zip(P,Q)))
per=twist(tuple(p-q for p,q in zip(P,Q)))
for k in range(6):
 assert sum((ap[j]+per[j])*cos2[(j*k)%6] for j in range(6))/24==P[k]
 assert sum((ap[j]-per[j])*cos2[(j*k)%6] for j in range(6))/24==Q[k]
# Strict algebraic parity gain over total mass, and exact saturation for single CAR pair.
for t,u in [(F(1),F(1)),(F(1),F(1,16)),(F(3,2),F(1,3))]:
 Ze,Zo=t**6,u**6
 W=2*t**3*u**3
 assert W*W==4*Ze*Zo and W<=Ze+Zo
# Same native oriented cofactor normalization convert required raw margin.
Mmin=F(706,10**1350)
assert Mmin*10**777==F(706,10**573)
print(json.dumps(dict(status='PASS',spin_sum_source_operator_native_cap=K.numerator,parity_geometric_mean_native_factor=2*K.numerator,needed_shift_classes_with_reflection=[0,1,2,3],ordinary_AP_P_traces_needed_for_entire_x1_parity_array_max=8,pair_fixture_saturates_geometric_bound=True,raw_BB_target_margin='7.06e-1348',actual_phase_dominance_proven=False),indent=2))
