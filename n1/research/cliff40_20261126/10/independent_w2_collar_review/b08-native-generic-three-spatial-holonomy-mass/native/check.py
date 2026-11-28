from fractions import Fraction as Q
Vs=36**3; V=36**4; m=Q(1,2592)
assert 3*(Q(3,20)+Q(1,512)) < Q(1,2)-Q(1,512)
assert 4*(Q(1,7)-Q(1,512)) > Q(1,2)+Q(1,512)
assert Q(1,2)-Q(10,9)/24 > Q(2,7)*(Q(3,2)+m)
assert Q(2,7)*Q(59,10)**2>Q(3,5)*16
assert Q(237,100)>Q(11,20)*4
assert Q(1,2)+Q(1,24)+Q(1,720)/(1-Q(1,56))<Q(11,20)
assert 8*(1-Q(1,2**8))>4*(1+Q(5,7)+Q(1,2**8))
assert Q(5,7)+Q(1,2**7)<Q(3,4)
p=Q(1,50);r=Q(1,7)
series=lambda x:x*(1+x)/(1-x)**3
tail=r**7*(49/(1-r)+14*r/(1-r)**2+series(r))
S=2*(24*series(p)+2*p/(1-p))+2*(24*tail+2*r**7/(1-r))
assert S<Q(6,5)
assert 2*Q(3,4)*S/(1-Q(3,100))<2
# Strict rational exponential bounds.
from math import factorial
assert sum(Q(4**i,factorial(i)) for i in range(8))>50
assert sum(Q(2**i,factorial(i)) for i in range(5))==7
assert sum(Q(2**i,factorial(i)) for i in range(5))+Q(2**5,factorial(5))/(1-Q(1,3))<8
assert Q(12*V*2592*16,2**45)<Q(1,16)
assert Q(48*V,2**45)<Q(1,16)
assert 3*Q(15,16)**3/32>Q(1,16) and 4*Q(16,15)**3<5
print('exact noncritical shell bound',float(S))
print('actual rooted orbital Haar Jacobian in (3,4); normalized generic signed unmarked mass ratio in (1/16,5)')
