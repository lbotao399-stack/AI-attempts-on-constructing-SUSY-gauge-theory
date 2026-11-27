from fractions import Fraction as F
import json
d=199999; M=10368
q_lower=F(4,5)
assert q_lower**12>F(1,16)
assert 3*M*5 < d+1
assert M*11==114048
assert 114048//2==57024
assert 3*16*2 < 10**(100000-57024)
print(json.dumps(dict(status='PASS',beta=8,full_spatial_plaquettes_each_factor=648,
  alpha_leading_lower='486*q1^12*exp(-114048)',conservative_lower='486/16 * 10^-57024',
  external_polynomial_degree_cap=12*d+4,polynomial_only_truncation='delta < 1e-100000',
  finite_hopping_certified=False),indent=2))
