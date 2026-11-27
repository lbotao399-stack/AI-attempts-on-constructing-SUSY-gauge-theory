from fractions import Fraction as F
from math import factorial
eps=F(1,10**20)
e=sum(F(15)**j/factorial(j)for j in range(101))+F(15)**101/factorial(101)/(1-F(15,102))
assert e<3300000
assert F(58,10)**6<40000
assert F(3,10**11)*eps*eps/(16*e*40000)>F(1,10**63)
assert F(41,10)*10**7*eps<F(1,10**11)
assert 2+F(8)/(1-F(34,1000))<F(103,10)
assert F(103,10)/(1-F(8,100)*F(103,10))<60
print('PASS exact mass, inverse and signed contribution scalar checks')
