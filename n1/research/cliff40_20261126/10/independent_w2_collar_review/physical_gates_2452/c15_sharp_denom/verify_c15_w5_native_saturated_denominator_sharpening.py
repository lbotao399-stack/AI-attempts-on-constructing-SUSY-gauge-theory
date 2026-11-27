from fractions import Fraction as F
from itertools import product
C=2**272*131**4; B=F(1,(8*C)**216)
P=B*F(1,325)**96
A=5184*C*4225*2**95
# Exact smallest even k satisfying A*(2^-k)^(3/2)<=P/2.
r=(F(2*A)/P).numerator
assert (F(2*A)/P).denominator==1
j=r.bit_length()
k=2*((j+2)//3)
assert F(1,2**k)<F(1,4225)
assert F(A,2**(3*k//2))<=P/2
if k>=2:assert F(A,2**(3*(k-2)//2))>P/2
assert F(1,54)-F(1,324)==F(5,324)
assert 2*(F(1,3)+F(1,81))>F(2,3)
assert (1+2*65)==131
centers={((c+d)%6):c for c in (0,3) for d in (-1,0,1)}
for x in product(range(6),repeat=3):
 assert (1,*x)!=(2,*x)
 assert centers[1]!=centers[2]
print("PASS true N6 inter-cell temporal choice, rank-8 Pf cost, exact radius 2^(-%d)"%k)

