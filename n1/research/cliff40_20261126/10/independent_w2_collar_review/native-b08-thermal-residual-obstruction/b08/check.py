from fractions import Fraction as F
from math import factorial
import json
N=18
p=F('4.76655131002')
def iv(n,J=64):
  t=lambda j:F(4**(2*j+n),factorial(j)*factorial(j+n))
  v=sum(t(j) for j in range(J+1))
  return v,v+t(J+1)/(1-F(16,(J+2)*(J+2+n)))
ratio=(iv(2)[0]/iv(1)[1])**4
sq=4*ratio*(p/8)**2*3*N**3
assert sq>F(11180) and sq>106**2-F(100)
assert (2*F(17878,100000)/3)**2*ratio>F(".07999")**2
# Native 3D independent-Haar plaquette witnesses (spatial torus, all axes).
from itertools import product,combinations
ls=[]
def d(x,i):
 q=list(x);q[i]=(q[i]+1)%N;return tuple(q)
for x in product(range(N),repeat=3):
 for i,j in combinations(range(3),2):
  ls.append(frozenset([(x,i),(d(x,j),i),(x,j),(d(x,i),j)]))
assert len(ls)==len(set(ls))==3*N**3
h=F('.01'); lo=F('.107'); hi=F('.958506')
assert (hi+h)/(1-h)<F('.99') and lo>h
mult=(1-h)**5*(lo-h)**11+(1-h)**11*(lo-h)**5
print(json.dumps(dict(native_orthogonal_complement_probe_count=len(ls),normalized_ground_trial_residual_squared_lower=float(sq),normalized_ground_trial_residual_lower=float(sq)**.5,physical_complement_norm_lower=float(sq),two_bin_trial_h=float(h),certified_outside_ratio_upper=float((hi+h)/(1-h)),two_bin_unnorm_symmetric_t6_factor=float(mult/2)),indent=2))
