from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from check import moments,I
import json
p=Path('fifth-spin2-mixed-sw-moment.json')
assert sha256(p.read_bytes()).hexdigest()=='03815d1160f8a18b6d8c55b026a0984aa027fa1d23f804bcd1b4c3165bc7d1c3'
p1=Path('fifth-spin2-first-sw-moments.json')
assert sha256(p1.read_bytes()).hexdigest()=='0beb3fd97c3623f55ce379dd00a4396fb7892281ec006b3393e2d6bc1952275c'
z=json.loads(p.read_text());z1=json.loads(p1.read_text())
c1=I(*map(F,z1['full_qsw_k0_all_first_q_s_w_sum_exact']))
c12=I(*map(F,z['complete_first_plus_complete_second_degree_k0_exact']))
c2=c12+I(-1)*c1;assert c1.h<0<c2.l
assert 1-moments(24)[2,0].l<F(36,100)**2
assert 1-moments(32)[2,0].l<F(3,10)**2
p0=Path('fifth-mode-majorant.json')
assert sha256(p0.read_bytes()).hexdigest()=='728e01ce113d922c7b4bd31a6212f34d74e5ba6e76b2a5be3c667d1f6f7b6504'
r=F(3,8);k=F(235,1000)
g=2*k/(1-2*k) # A0^{-1} Δ_qsw K
physical_M=F(9,4)*F(78,1000)*F(36,100)*F(3,10)
M=physical_M*(1+r*g)**12
D=F(1,10**6)
tail=M*sum((D/r)**j for j in range(3,13))
# Uniform cubic coefficient majorizer over 0<lambda<=D.
T=tail/D**3
quotient_upper=c1.h + c2.h*D + T*D**2
assert quotient_upper<0
# For lambda=1 the direct physical amplitude is tighter than analytic disk tail.
at_one_direct=physical_M+max(abs(c12.l),abs(c12.h))
cut=-c12.h
print(json.dumps(dict(status='NATIVE_COMMON_KINETIC_GRADE_POLYNOMIAL_REMAINDER_AND_FORMAL_WEAK_NEGATIVITY',
 total_exact_max_kinetic_degree=12,complex_Cauchy_radius_exact=str(r),complex_common_bound_display=float(M),
 actual_c1_display=[float(c1.l),float(c1.h)],actual_c2_display=[float(c2.l),float(c2.h)],
 tail_abs_coefficient_bound_for_lambda_in_0_to_1e_6_display=float(T),
 strict_qsw_negative_on_formal_common_grade='0 < lambda <= 1e-6 (not physical)',
 scaled_f_lambda_over_lambda_upper_display=float(quotient_upper),
 physical_lambda_one_remainder_absolute_direct_upper_display=float(at_one_direct),
 physical_lambda_one_remainder_required_pos_threshold_display=float(cut),
 physical_lambda_one_remainder_bound_vacuity_factor_display=float(at_one_direct/cut),
 physical_lambda_one_sign_unknown=True)))
