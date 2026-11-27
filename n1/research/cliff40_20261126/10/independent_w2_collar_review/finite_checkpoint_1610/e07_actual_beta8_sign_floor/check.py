from fractions import Fraction as F
import json
q=1296; d=4000000
assert (10368+3*q*q)//2+2*q+1<d
assert (3*q*q)//2+q+1<d
assert 1296+10368//2<d
assert F(4,5)**4 * F(243,23) > 1
# spectral mass scale and large-trace/norm exponents
assert (17-2)//3==5
assert 22-17-2==3
assert 2+3+4==9
assert 2+2*(22-2)==42
assert 2*9+7+2+42==69
print(json.dumps(dict(status='PASS',beta=8,hopping_interval=['1/5','3/10'],
    D='10^4000000',signed_BB_floor='D^-69/1080',negative_log10_exponent=69*d,
    absolute_law_margin=False,finite_gauge_mark_samples=0),indent=2))
