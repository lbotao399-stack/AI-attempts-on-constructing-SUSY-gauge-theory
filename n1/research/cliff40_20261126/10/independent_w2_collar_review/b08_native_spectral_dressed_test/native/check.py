from fractions import Fraction as F
L=3*36**3; q=2*L; n=2**72; D=2**76
assert (2*n+8)*D+2*q < 2**150
assert 4*1547934105600*4<2**45
assert 3*q*q+4*q+2*2**45*L+3*q<2**64
# (3/4)^3<1/2, plus room to absorb 4 q.
assert F(3,4)**3<F(1,2)
assert n//3-21>2**69
assert (151+152//2**5)*2**151 * L + 2**66 < 2**179
assert 30*2**183+2*2**181+2**80+100<2**190
print('PASS native polynomial degree, exponent budgets, and spectral threshold arithmetic')
