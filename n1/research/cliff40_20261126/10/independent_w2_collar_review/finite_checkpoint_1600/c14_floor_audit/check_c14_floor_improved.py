from fractions import Fraction as F
from math import factorial
def lo(x,n=60):return sum(x**i/factorial(i) for i in range(n+1))
q=F(124416,165887); P=648;d=1296;r=F(3,20)
# char coefficient lower .0335 verified directly.
hh=sum(F(16)**i/(factorial(i)*factorial(i+1)) for i in range(21))
eu=lo(F(8),50)+F(8)**51/factorial(51)/(1-F(8,52))
assert hh/eu>F(335,10000)
assert lo(F(34,10))>F(10000,335)
assert lo(F(827,1000))>1/(1-q*q)
assert lo(F(731,100))>5/r**3
assert lo(F(694,1000))>2
assert F(2,3)*F(7,22)*F(149,150)**2>F(1,5)
assert F(1,10)-F(1,10)**3/6>r/2 # angular cap alpha<1/5
assert q/(3*(1-q))<F(10001,10000)
# exp(6/5) > (3+sqrt(13))/2 via 3.606>sqrt(13).
assert F(3606,1000)**2>13
assert lo(F(6,5))>(3+F(3606,1000))/2
floor= -(P-360)*F(34,10) - 4*P*(F(731,100)+64*r*r) - 3*d*F(827,1000) - 32*P-d*F(694,1000)-6*d*(F(6,5)+F(1,10000))
print(floor,float(floor))
assert floor> -58000
