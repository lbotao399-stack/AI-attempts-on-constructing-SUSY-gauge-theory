from pathlib import Path
import hashlib
from fractions import Fraction as F
from math import factorial
d=Path(__file__).resolve().parent
p=d/'verify_c15_seven_white_offdiagonal.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='dc8017bc8dcebf7af661193312aa7f99cbaa5915f0a948ec21bf2d6aec3ce069'
en={'__file__':str(p)}
exec(compile(p.read_text(),p.name,'exec'),en)
pairs={tuple(sorted((i,i^1))) for i in range(16)}
assert len(pairs)==8 and {x for e in pairs for x in e}==set(range(16))
assert sum(len(e) for e in pairs)==16
a=F(17,200)
zlo=F(693147180559,10**12);zhi=F(693147180560,10**12)
def gamma(z):return a*z*z+6*(4*a*z*z)**2/9
def et(t):
 lo=sum(t**j/factorial(j) for j in range(30))
 hi=lo+t**30/factorial(30)/(1-t/31)
 return lo,hi
el,_=et(4*gamma(zlo));_,eh=et(4*gamma(zhi))
rlo,rhi=F(5226,100000),F(5227,100000)
assert rlo<(1-1/el)/4<(1-1/eh)/4<rhi
slope=(1-(1-2*rlo)**8)/16
assert slope>F(3665,100000)
assert 11171*(1-slope*F(7429,1000))<8135
assert 11171*(1-slope*F(8272,1000))<7790
al=F(348,1000)*46;cl=F(4316,10000)*55
au=F(5684,10000)*F(142,100)*8135
cu=F(652,1000)*F(142,100)*7790
assert al/(al+cu)>F(221,100000)
assert cl/(cl+au)>F(36,10000)
optimistic=11171*(1-2*rhi)**8
assert optimistic>4600
assert optimistic*(1-4*a*zhi*zhi)>3800
assert 2911<99*cl/(F(5684,10000)*F(142,100))<2912
print('PASS actual temporal source matching, .00221<p<.9964 and certificate structural cap')
