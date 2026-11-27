from fractions import Fraction as F
import json
assert 1-9*F(251,1000)**2>F(43,100)
assert F(43,100)**648>F(1,10**240)
assert F(43,100)**108>F(1,10**40)
assert F(648,520*486)==F(1,390)
assert F(4,5)**4 * F(1,8) /390 >F(1,10**4)
S6=1+4*F(819,1000)**6+9*F(59,100)**6
assert (F(43,100)*S6)**648>10**29
assert F(1,10**(6*44-106))==F(1,10**158)
print(json.dumps(dict(status='PASS',max_spatial_staple_t=32,perp_variance_lower='1/260',
     m1_over_Zspatial_lower='1e-44',sufficient_thermal_ratio_upper='1e-106',
     ratio_vacuum_floor='>1e-240',one_slice_ALT_upper_floor='>1e29',
     actual_thermal_ratio_upper_verified=False,actual_ABS_sign=False),indent=2))
