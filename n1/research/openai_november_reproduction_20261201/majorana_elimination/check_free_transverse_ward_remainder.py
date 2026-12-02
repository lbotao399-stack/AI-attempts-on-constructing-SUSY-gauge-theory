"""Exact spherical and radial coefficients in the free Ward comparator."""
from fractions import Fraction as Q
from math import factorial
s4=Q(3,5); s6=Q(3,7); s44=3*Q(1,9)+6*Q(1,105)
a=(1+s4)/4; a2=(1+2*s4+s44)/16
v=(s6-s44)/2
ang=(a2-a*a)/256; trans=v/1024
assert a==Q(2,5)
assert a2==Q(17,105)
assert ang==Q(1,134400)
assert trans==Q(1,53760)
assert ang+trans==Q(1,38400)
w=Q(factorial(9),6)
assert w*ang==Q(9,20)
assert w*trans==Q(9,8)
assert w*(ang+trans)==Q(63,40)
assert w*((a/16)**2+ang+trans)==Q(315,8)
assert trans/(ang+trans)==Q(5,7)
assert trans/((a/16)**2+ang+trans)==Q(1,35)
print("11 exact free angular, spectral and radial checks passed")
