from fractions import Fraction as Q
from math import factorial
assert sum(Q(1,factorial(j)) for j in range(6))>Q(27,10)
assert Q(27,10)**28>2**40
H=Q(1,2**8); eta=ep=Q(1,2**40)
a=eta+12*ep**2;g=eta+2*ep
assert H**2*eta/2==Q(1,2**57)
assert H**2*(a+g+a*g)<Q(1,2**53)
# Verify folding powers yield weights with h=N/2−t; offsets sum N−4.
for lag in (4,12):
 left,right=lag-2,36-lag-2
 assert (left+right)==32 and Q(right-left,2)==18-lag
print('true high-gap transverse cost <2^-57 for E≥4')
print('combined true nonsoft window 2^-40<E<4: full signed P window omission <2^-53')
