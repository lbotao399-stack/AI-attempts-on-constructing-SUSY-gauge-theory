from fractions import Fraction as F
from math import factorial,log10
import json
def pure_e(x):
 t=s=F(1)
 for k in range(1,90):t=t*x/k;s+=t
 return s,s+t*x/F(90)/(1-x/F(91))
assert pure_e(F(3))[1]<21
assert pure_e(F(8))[1]<2981
assert 21**6<10**8 # e^(104/6) < e^18
# True normalized heat k8(1)=e^8/z(8).
t=s=F(4)
for k in range(1,60):t=t*16/F(k*(k+1));s+=t
assert s/4>F(999,10) and 2981/F(999,10)<30
# Ratios I_(n+2)/I_(n+1) <=4/(n+2), next weighted term <=4(n+2)/(n+1)^2.
def upper(N):
 n=N+1
 assert 16 < (n+2)*F(1,2)
 assert F(4*(n+2),(n+1)**2)<F(1,2)
 return F(10**8*648*30**647*4*(n+1)**2*4**n,factorial(n+1))
s=upper(680); h=upper(2900)
assert s<F(1,10**255) and 12*s<F(1,10**254)
assert h<F(1,10**6000)
Z_relative=21**35*30**3888
m0_rel=F(32,10**12)**6/Z_relative
assert m0_rel>F(1,10**5854)
l=F(4,10**12)**6*F(1,10**5854)
assert l-h>F(1,10**5923)
def logF(x):return log10(x.numerator)-log10(x.denominator)
print(json.dumps({'actual_Z_tail_cutoff_N680_unmarked_upper':'1e-255','actual_Z_tail_cutoff_N680_marked_G1_row_upper':'1e-254','actual_Z_cutoff_N2900_unmarked_upper':'1e-6000','actual_Z_3D_compressed_Gram_min_eig_N2900_strict':'1e-5923','native_m0_power6_over_Z_exact_lower_used':'1e-5854','directed_decimal_log_caps':[logF(s),logF(12*s),logF(h)],'physical_whole_649_complement_not_claimed':True}))

