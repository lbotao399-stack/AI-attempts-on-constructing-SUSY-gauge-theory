from fractions import Fraction as F
from math import factorial,ceil
L=3*36**3
for k in (1,2,16,36):
 assert 2*(1-F(2*k+3,2*k+6))==F(3,k+3)
 for r in range(k+1):
  assert (r+1)*factorial(r)<=(k+1)*factorial(k)
for Bh,d in ((F(11,7),F(1,53)),(F(1),F(1,10))):
 k=ceil(15*L*(Bh/d)**2)
 assert 15*L*Bh**2<=d*d*(k+3)
print('PASS explicit kernel beta moment, directed degree, and factorial inverse roster')
