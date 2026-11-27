from fractions import Fraction as F
from math import factorial
def lo(x):return sum(x**i/factorial(i) for i in range(61))
assert lo(F(231,100))>10 and lo(F(5,2))>12 and lo(F(412,100))>61
r=F(1,10**25)
assert 60/(1-960*r)<61
assert 8*7776*4+7776*960/(1-960*r)<8*10**6
assert 2444*(7*61+58560+4*60)<15*10**7
assert 150000*32*10**6*r+15*10**7*r<F(1,10**12)
assert 5183*(75*F(231,100)+F(5,2))+7776*F(412,100)+5059*F(231,100)+160+24<960000
assert 8*7770*F(44,1000)**2/2+96<160
print('PASS exact robust exterior error and cylinder mass scalar checks')
