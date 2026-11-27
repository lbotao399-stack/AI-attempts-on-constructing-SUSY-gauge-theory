from itertools import product
from fractions import Fraction as F
from math import factorial
w=[sum(p) for p in product((-1,0,1),repeat=4)]
axial=[F(sum((x+t)%6==0 for t in w),len(w)) for x in (0,3)]
alpha=[a*b*c for a,b,c in product(axial,repeat=3)]
assert axial==[F(19,81),F(8,81)]
assert sum(alpha)==F(1,27)
assert -2*sum(alpha)/4==F(-1,54)
assert -sum(alpha)/4==F(-1,108)
lo=F(693147180559,10**12); hi=F(693147180560,10**12)
t=2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(16))
assert lo<t<t+F(9,4*33*3**33)<hi
xl=lo*lo/2; xu=hi*hi/2
def coeff(k):return F(1,factorial(k)*factorial(k+1))
# pref = z/(27 sqrt(2)), derivative product = z²/(54) times Z_x/Z.
Zupper=sum(coeff(k)*xu**k for k in range(20))+coeff(20)*xu**20/(1-xu/(21*22))
Dlower=sum(k*coeff(k)*xl**(k-1) for k in range(1,20))
assert hi*hi/(2*27**2)<F(1816,100000)**2
assert lo*lo/54*Dlower/Zupper>F(428,100000)
print('PASS native fixed-exterior root: z² derivative -1/108, actual log K derivative (-.01816,-.00428)')
