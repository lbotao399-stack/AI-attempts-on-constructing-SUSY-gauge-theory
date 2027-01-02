"""Rational bounds at the first physical factor-three lift."""
from fractions import Fraction as F

# sqrt(56)/60 < 1/8 and the small-mean alternative.
assert 56*64 < 3600
assert 1-F(1,256) > F(127,128)**2
assert (F(127,128)-F(1,8))**2/2 > F(3,8)
assert F(707,1000)**2 < F(1,2)
assert (F(3,8)-F(293,1000))/14 > F(1,171)
assert 171**2 < 30000
# e^x - 1 <= x/(1-x) for 0 <= x < 1
a = F(1,10**12)
dh = 8*a/(1-a)
assert 5*dh < 1
assert 5/(1-5*dh) <= 6
assert F(7,2)*30*dh+16*a/(1-16*a) < F(1,60000)
# Power series in the cell projection factor and the marked path.
assert 81*81*F(1,81) == 81
assert 9*9 == 81 and 32*81 == 2592
print("OK | c=1/30000, exponent 1e-12, both contours and cell counts")
