from fractions import Fraction as F
N=36; V=N**3; q=6*V; L=3*V
assert q==279936 and 20*L==2799360
assert F(18*q,1) < 2**23
assert 18*5*q+56+6+q<120*q
assert 120*q-400*q < -180*q-2
assert 20-2**45+120*q < -180*q-3
rho=F(2592,2593)
assert 2*V*rho**9*(1-rho)>35
print('PASS full native N36 conditional collar/fibre exponent budget including spectator product')
