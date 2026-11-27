from fractions import Fraction as F
from math import factorial
import json
def b(n):
 t=F(4**n,factorial(n));s=t
 for k in range(1,80):
  t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
r=[(b(n+1)[0]/b(1)[1],b(n+1)[1]/b(1)[0]) for n in range(3)]
q1,q2=r[1:]
assert q1[0]**8 > q2[1]**4
assert q1[0]**6*q2[0] > q2[1]**4
assert q2[0]**4>F(1,9)
# Bare gauge kinetic identity on local Fock singlets, exact odd degeneracy.
odd=8**216//2
assert odd>10**194 and 649*10**191<odd
print(json.dumps({'native_heat_min_frame_gt':'1/9','heat_sandwich_constants':[1,9],'frame_rank':649,'bare_K_true_trivial_center_odd_plain_singlet_dimension':str(odd),'bare_K_frame_capture_lt':'1e-191','actual_operator_lower_target':'Tr(Pi_W X^6)/Z_odd,center >1e-160 sufficient'}))

