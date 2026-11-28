from fractions import Fraction as F
l=[F(1,8),F(1,2),F(3,4)]; z=[F(2,7),F(5,9),F(11,17)]
m=lambda n:sum(a*a*b**n for a,b in zip(z,l))
for a in (F(1,3), F(1), F(7,8)):
 assert sum(q*q*(1-(b/a)**9)**2 for b,q in zip(l,z))==m(0)-2*m(9)/a**9+m(18)/a**18
h=m(9)/m(18)
assert m(0)-2*h*m(9)+h*h*m(18)==m(0)-m(9)**2/m(18)>=0
assert F(17,2)+F(1,2)==9
print('PASS exact original-epoch degree, nonnegative directional deficit and scale optimizer')
