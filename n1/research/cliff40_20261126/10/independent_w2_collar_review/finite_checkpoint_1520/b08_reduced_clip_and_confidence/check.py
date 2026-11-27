from fractions import Fraction as F
from math import factorial,isqrt
import json
V,E=1296,5184
eta=F(1,41472)
x=F(81,64)*eta
a=F(2473,100000); b=F(1,36)-F(1,10**5); green=F(141200561,467026560)
assert b*b<=(1-2*x)/V and b>a and (b-a)**2>=x*green
delta=F(9,1152)/(432*a)
sqrt_2x=F(9,1152); assert sqrt_2x**2==2*x
q=(sqrt_2x/a+2*delta*72)**2
net=int(16/delta**2)
l=net**V*q.numerator**E
r=(4*q.denominator)**E*factorial(E)
lo,hi=14000,15000
while lo+1<hi:
 k=(lo+hi)//2
 if l*10**k<r: lo=k
 else: hi=k
assert l*10**lo<r<=l*10**(lo+1)
from math import ceil
Tn=ceil(1412/(x-eta)); T0=ceil(1412/x)
assert Tn<225_000_000 and T0<50_000_000 and lo>5062+9225
print(json.dumps(dict(energy_cap=str(x),Haar_exponent=lo,new_uniform_clip=Tn,new_zero_mass_clip=T0,
 abs_bias_exponent=lo-5062-9224,signed_bias_exponent=lo-5062-9225),sort_keys=True))
