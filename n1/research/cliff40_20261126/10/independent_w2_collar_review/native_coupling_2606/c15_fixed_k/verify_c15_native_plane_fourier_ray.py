from fractions import Fraction as F
from math import factorial,comb
lo=F(693147180559,10**12); hi=F(693147180560,10**12)
atanh=2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(16))
assert lo<atanh<atanh+F(9,4*33*3**33)<hi
def Z(x, upper=False): # x = parameter squared / 4
    poly=sum(x**k/F(factorial(k)*factorial(k+1)) for k in range(20))
    return poly+(x**20/F(factorial(20)*factorial(21)))/(1-x/(21*22)) if upper else poly
def ratio_power(c,d): # c,d are cos²(theta / 2)
    return (Z(lo*lo*c)/Z(hi*hi*d,True))**8
r0=ratio_power(F(1,2),F(9,25))
r1=ratio_power(F(16,25),F(1,2))
r2=ratio_power(F(16,25),F(9,25))
assert r0>F(1297,1000) and r1>F(1293,1000) and r2>F(1678,1000)
print('lower ratio bounds:',*[float(r) for r in (r0,r1,r2)])
a=16*hi
err=a**48/F(factorial(48))/(1-a/49)
assert err<F(1,10**10)
assert a*a<8*32 # stronger actual use: (2z)^2/4 = z²<1
assert hi**2<1
n=comb(78,32) # all 32-coordinate monomials of degree <=46
even=sum(comb(31+k,31) for k in range(0,47,2))
print('tail:',float(err),'moment row monomial upper count',n,'even count',even)
