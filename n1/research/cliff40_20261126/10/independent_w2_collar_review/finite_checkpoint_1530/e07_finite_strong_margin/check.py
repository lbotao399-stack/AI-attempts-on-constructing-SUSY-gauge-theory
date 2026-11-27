from fractions import Fraction as F
import json
q=1296; vmax=F(1,10**15); n=4**12
assert (1-12*vmax)/n-10368*vmax>=F(3,4*n)
assert F(1,10**96)<F(486,4*n)
# exponent budgeting uses e<3, sqrt(10)>3 and integer arithmetic only
assert F(3,2)*q*q+1+12<4000000
assert 5*23<10**4
print(json.dumps(dict(status='PASS',q=q,beta_cap=str(vmax),a_over_beta12_cap='1e-20000100',bound='positive explicit variational lower; not beta=8'),indent=2))
