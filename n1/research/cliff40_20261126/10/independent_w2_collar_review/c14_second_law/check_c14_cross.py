from fractions import Fraction as F
from math import atanh,tanh
# A pair of disjoint index-supported unit shifts on symmetric PD L0.
a,b,u=F(3),F(2),F(1,3)
d=lambda s,t:(a+s)*(b+t)-u*u
rat=d(1,1)*d(0,0)/d(0,1)/d(1,0)
# Explicit rectangular determinant ratio cancellation leaves -u².
assert d(1,1)*d(0,0)-d(0,1)*d(1,0)==-u*u
assert rat<1
worst_square=u*u/d(0,0)**2
# -log(rat) <= (1-rat)/rat <= integrated sup directional cross-supply.
assert (1-rat)/rat <= worst_square
print('PASS exact rank-one two-direction determinant control',rat,worst_square,18*tanh(1),atanh(1/18))
