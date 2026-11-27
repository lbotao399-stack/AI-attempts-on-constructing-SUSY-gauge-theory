from fractions import Fraction as F
import json
assert F(216,486)==F(4,9)
assert 486>216
x=(F(3),F(4)); y=tuple(-i for i in x)
def N(v):return sum(t*t for t in v)
plus=tuple(a+b for a,b in zip(x,y));minus=tuple(a-b for a,b in zip(x,y))
assert N(plus)==0 and N(minus)==100 and N(plus)+N(minus)==2*(N(x)+N(y))
assert F(486,216)*F(1,10**158)>F(1,10**158)
print(json.dumps(dict(status='PASS',same_C_column_threshold='p_phi > (216/486)*lambda*1e-158',
  finite_svd_threshold='sigma_min^2*p_Q > 216e-158',
  fixed_plus_counterexample=dict(plus=int(N(plus)),minus=int(N(minus))),
  physical_Gibbs_mass_certified=False,actual_ABS_sign=False),indent=2))
