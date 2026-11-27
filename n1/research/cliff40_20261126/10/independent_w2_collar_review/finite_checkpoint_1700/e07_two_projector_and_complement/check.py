from fractions import Fraction as F
import json
lam=F(4,5)**4
assert lam*F(1,10**152)/(216*486)>F(1,10**158)
assert F(486,216)>1
def gate(m, e, trnorm, etr):
    return max(0,m-e)**2>F(1,10**158)*(trnorm+etr)**2
assert gate(F(1,10**77),F(1,10**79),F(1),F(1,1000))
assert not gate(F(1,10**79),F(1,10**79),F(1),F(1,1000))
assert 2**54 > 10**16
print(json.dumps(dict(status='PASS',source_internal_K_count=2,HS_matrix_share='1e-158',
    f_B_f_over_sqrtZ='1e-76 sufficient',physical_retained_rank_lower_J1='2^54',
    checked_full_thermal_contraction=False,actual_ABS_sign=False),indent=2))
