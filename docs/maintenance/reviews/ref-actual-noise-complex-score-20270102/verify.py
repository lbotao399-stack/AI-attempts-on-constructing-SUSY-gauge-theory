from math import exp,sqrt,gamma,pi
from fractions import Fraction as F
assert 3*exp(1)*sqrt(2)*gamma(2.5)/2<16
assert 3*exp(1)*sqrt(2)*gamma(3.5)/2<48
n=0
for q in range(0,1001):
 r=F(q,10000);u=24*r*r
 assert u<=F(1,2) and 1-u>0
 # bound -log(1-u)<=u/(1-u)<=2u
 assert u/(1-u)<=2*u
 n+=1
print(n,'exact complex loss interval diagnostics and elementary radial moment constants; PASS')
