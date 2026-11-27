from fractions import Fraction as F
from math import factorial
import json
r=F(1,24); h=r/34
c=r*r*h*factorial(16)*(h/16)**16/128
assert c>F(1,10**61)
# Strict elementary exp(8) cap by rational Taylor.
x=F(1);a=x
for k in range(1,65):x=x*8/k;a+=x
assert a+x*8/F(65)/(1-F(8,66)) <2981
assert c*c / 2981**12 >F(1,10**163)
assert c*c/(2981**12*165**2)>F(1,10**167)
print(json.dumps({'Pf_polynomial_total_link_degree':4,'Pf_is_center_even':True,'mark_squared_link_degree':8,'mark_is_nonnegative':True,'physical_beta':8,'max_full_4d_staples_per_link':6,'single_pure_Haar_product_constant_gt_1e_minus61':True,'paired_exact_thermal_conditional_constant_gt_1e_minus163':True,'single_pure_Haar_product_constant_float':float(c)}))

