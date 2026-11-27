from math import factorial
from fractions import Fraction as F
import json
d=sum(n*n for n in range(1,8)); assert d==140
r=F(1,560); assert 2*d*r==F(1,2)
ex=t=F(1)
for k in range(1,65):t=t*8/k;ex+=t
assert ex+t*8/F(65)/(1-F(8,66))<2981
var=2*r*r/F(2981**8);assert var>F(1,10**33)
def bess(n):
 t=F(4**n,factorial(n));s=t
 for k in range(1,80):t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
base_lo,base_hi=bess(1)
q1l,q1u=bess(2)[0]/base_hi,bess(2)[1]/base_lo
q2l,q2u=bess(3)[0]/base_hi,bess(3)[1]/base_lo
D0lo=486/q1u**4
Dppu=F(1,2)/q2l**4+F(3,4)*635/q1l**8+12*q1l**-6*(F(3,16)+F(9,16)/q2l)
assert D0lo>1000 and Dppu<2400
assert var*D0lo/Dppu>F(4,10**34)
assert F(4,10**34)**6==F(4096,10**204)
assert 1-F(1,2)**2==F(3,4)
print(json.dumps({'actual_norm_source_leg_dimension_on_one_link':d,'true_same_measure_conditional_variance_chi1_strict_lower':'1e-33','variance_checker_display':float(var),'true_orthonormal_W_metric_first_diagonal_lower_display':float(D0lo),'true_orthonormal_W_metric_face_diagonal_upper_display':float(Dppu),'AP_half_vector_det_lower_normalized_by_m0_power12':'4.096e-201','constructed_exact_normalized_plus_minus_offdiag':[-.5,.5],'constructed_exact_normalized_plus_minus_det':.75,'no_native_thermal_Z_evaluated':True,'no_global_G1_claim':True}))

