from fractions import Fraction as F
from itertools import product
def f(x,s2):return 1/(x*(x*x+s2))
# In dimensionless p/pi units, the temporal k=0 contribution signs are
# exact rationals while the nonzero angular weights are positive separately.
for nc in (4,12,704):
 p0s=[F(k,nc) for k in range(1,nc,2)]
 assert len(p0s)*2==nc
 for p0,s2,k in product(p0s,(F(0),F(1,16),F(3)),range(4)):
  a=p0+2*k;b=2*(k+1)-p0
  assert 0<a<b and f(a,s2)>f(b,s2)
 print(f'nc={nc}: exact AP temporal class / paired controls PASS')
# Strict lower at least (4/pi²)(1-(P/(2pi-P))³)/P grows in nc
# using sin(P/2) >= P/pi, P=pi/nc. Reduced under pi < 4:
for nc in (4,12,704):
 print('IR lower (dimensionless rational)',nc,F(nc,16)*(1-F(1,2*nc-1)**3))
