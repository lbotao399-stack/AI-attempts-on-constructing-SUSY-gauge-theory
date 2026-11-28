from fractions import Fraction as F
from math import factorial
z=F(694,1000); A=F(129,125)
# e^u <= 1/(1-u) for 0<=u<1, covers every I_(n+1) tail n>=2.
assert 1/(1-z*z/16)<A
at=lambda n:A*A*(z/2)**(2*n)/factorial(n)**2
assert (z/2)**4/144<F(1,9000)
eps=F(39,10000)
assert at(2)/(1-F(1,9000))<eps
T=((1+eps)/(1-eps))**2
assert T<F(1016,1000) and T*T<F(1032,1000)
print('PASS whole selected parity-even effective law at z=log2: density ratios reciprocal <1.016; sign margin <1.032')
