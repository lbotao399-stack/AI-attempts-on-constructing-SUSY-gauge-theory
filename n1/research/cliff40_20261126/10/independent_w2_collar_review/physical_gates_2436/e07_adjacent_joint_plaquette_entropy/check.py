from fractions import Fraction as F
from math import factorial
import json
def I(n):
 z=F(4)**n/factorial(n);S=z
 for j in range(1,65):
  z*=F(16,j*(j+n)); S+=z
 q=F(16,65*(65+n));return S,S+z*q/(1-q)
assert I(2)[1]/I(1)[0]<F(82,100)
assert I(3)[0]/I(1)[1]>F(59,100)
assert I(3)[1]/I(1)[0]<F(60,100)
assert (1+3*F(59,100))/4-F(82,100)**2>F(1,50)
assert (1-F(60,100))/4>F(1,50)
a=F(82,100)
price=8*(4*sum(1+a**(4*t) for t in range(1,6))+1+a**5)
assert price<200
assert F(23,10)*357>4*price
assert sum(F(23,10)**j/factorial(j) for j in range(41))+F(23,10)**41/factorial(41)/(1-F(23,420))<10
e=F(1,32); v=64*F(1,50)**4;gain=(8*e-e*e)*v
assert (1+a)**4<16
assert gain>F(25,10**7)
print(json.dumps(dict(status='PASS',max_log_gain_per_touched_chain_upper=200,min_conditional_chains_needed_to_beat_previous_lower=5,adjacent_native_plaquette_log_gain_lower=str(gain),joint_reweight_on_first_transitions=4,threshold_claim_scope='unchanged base/L and all untargeted conditional chains; reference certificate only'),indent=2))
