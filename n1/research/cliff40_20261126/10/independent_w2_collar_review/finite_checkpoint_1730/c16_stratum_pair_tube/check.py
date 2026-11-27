from fractions import Fraction as F
G=47; dU=14; q=F(362,5000)
assert G+G**2*dU*dU*2/(1-q)<10**6
r=F(1,10**22)
assert 16*r*10**6<F(1,2)
assert 2*7776*(2*10**6)**2*16*r<F(1,1000)
assert 2*7776*10**6 < 77760000000
assert 35*r*16<F(1,1000)
assert F(609,10000)-F(1,1000)>F(59,1000) and F(346,10000)-F(1,1000)>F(33,1000)
assert F(59,1000)*F(33,1000)/2>F(9,10000)
assert 54432+125000+5059+55+352512==537058
assert 537059+37+4<537105
print('PASS strict fixed-stratum negative pair contribution below -1e-537105')
