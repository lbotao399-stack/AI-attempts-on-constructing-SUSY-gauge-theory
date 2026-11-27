from fractions import Fraction as F
from math import factorial
n=50
elo=sum(F(1,factorial(i)) for i in range(n+1))
ehi=elo+F(2,factorial(n+1))
assert elo**1136 < ehi**1136 < 10**494 < elo**1138
neg,mark,bad,C=F(1,10**494),F(1,10**491),F(1,10**484),1412*10**7
def error(r):return 2*r*(mark+neg*(C+r*bad))/(1-r*neg)
for k,goal in ((556,F(1)),(542,F(1,10**12))):
    assert error(ehi**(2*k)) < goal < error(elo**(2*(k+1)))
assert ehi**128 < 4*10**55
assert error(ehi**128)<F(11,10**429)
assert 6==2*3 and 4*2**4==64
print("largest guaranteed positive k=568; marked tolerance k: <1 -> 556, <1e-12 -> 542")
print("matching N6->N2 has 64 links: negative/positive <4e-439, marked correction <1.1e-428")
