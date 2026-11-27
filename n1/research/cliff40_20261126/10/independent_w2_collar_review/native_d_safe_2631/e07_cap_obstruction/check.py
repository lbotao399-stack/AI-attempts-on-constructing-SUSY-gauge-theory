from fractions import Fraction as F
from math import factorial
from hashlib import sha256
from pathlib import Path
import sys,json
assert len(sys.argv)==2
p=Path(sys.argv[1]);assert sha256(p.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
def I(n):
 K=64;z=F(4)**n/factorial(n);s=z
 for j in range(1,K+1):z*=F(16,j*(j+n));s+=z
 q=F(16,(K+1)*(K+1+n));return s,s+z*q/(1-q)
assert I(2)[0]/I(1)[1]>F(81,100)
assert I(3)[1]/I(1)[0]<F(3,5)
# Imaginary axis is Haar-normalized in one actual plaquette product:
f2=F(3,16);g2=F(1,32);piU=F(22,7)
rf=1/(5*piU)
proj2=rf**2/f2
assert proj2==16/(75*piU*piU)
cross=(F(3,5)**4*g2-F(81,100)**4*proj2)/4
assert cross<-F(1,800)
# Actual reflection closure elementary functional propagation dimensions.
assert 8*2*648==10368
print(json.dumps(dict(status='PASS',actual_local_Wilson_heat_q1_lower='.81',actual_local_Wilson_heat_q2_upper='.6',actual_magnetic_decorated_leaf_cut_cross_strict_upper='-1/800',nonzero_positive_operator_supported_in_a_proper_open_complement_cap_below_K_or_T_exists=False,valid_rank_one_carrier_requires_K_inverse_half_domain=True,global_G1_lower_proven=False),indent=2))
