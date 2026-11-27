from fractions import Fraction as F

R = 94**4
c = 94
d0 = F(1, 2**12)
a = F(1, 2**733)
assert 109 // 2 * 2 + 8 == 116
assert (116 + 2) // 2 == 59
assert F(6, 7)**2 < F(3, 4) and F(240, 3) * F(7, 6) < c
assert 216 * R * (c*d0)**7 < F(1, 2)
assert a <= d0**2/216 and a <= F(1, 4225) and 144*a <= F(1,4)
B = (d0**2 / 281)**96 / 2
A = 216 * R * (12*c)**7 * 4225 * 2**95
assert A**2 * a**9 < B**2
assert A**2 * (2*a)**9 >= B**2
assert c*F(1,4)>1
print('PASS: degree, marginal slab constants, majority, and strict signed radius 2^-733; diagnostic bound remains trivial')
