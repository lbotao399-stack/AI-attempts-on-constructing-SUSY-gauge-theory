from fractions import Fraction as F
r=F(1,1000); eta=F(1,41472)
assert (1-eta-16*r-F(1,10))**2>F(3,4)
assert 8*6*6**4*8*r*r<F(1,2)
a,b=F(3,5),F(4,5)
assert (a**3-3*a*b*b,3*a*a*b-b**3)==(F(-117,125),F(44,125))
assert 7776+5059+55==12890
assert 9*5184-(5059+9224+55)==32318
print('PASS strict AP floor >1/10, weak Wilson penalty, holonomy q^3 and exponents')
