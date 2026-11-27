from fractions import Fraction as F
from math import factorial
# g=s/4−s^3/96: g'+3g/s+g² =1−s^4/192+s^6/9216.
assert F(-1,32)-F(3,96)+F(1,16)==0
assert -2*F(1,4)*F(1,96)==-F(1,192)
assert F(1,96)**2==F(1,9216) and F(1,192)/F(1,9216)==48
zl=F(693147180559,10**12);zu=F(693147180560,10**12)
assert (8*zu)**2<48
assert 4+3*(2*2+4*F(1,2))==22
assert F(4*22,384)==F(11,48)
c=zl**2/2-F(11,48)*zu**4
assert c>F(1873,10000)
for m,l in ((F(24943,1000),106),(F(2316,100),76),(F(1879,100),F(337,10))):
 assert sum((c*m)**k/factorial(k) for k in range(24))>l
alo=F(39,50)*F(84,100)*106
clo=F(39,50)*F(1161,10000)*76
ahi=F(25,24)*F(8839,10000)*7700
chi=F(25,24)*(1-(1-F(834,10000))**2)*8563
assert alo/(alo+chi)>F(464,10000)
assert clo/(clo+ahi)>F(969,1000000)
print('PASS exact native black Haar logarithmic lower and full same-law odds bounds')
