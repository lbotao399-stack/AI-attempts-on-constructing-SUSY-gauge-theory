from fractions import Fraction as F
from itertools import product
from math import prod
n=0
# Exact count shells for all-AP centered integer momenta; p_max represented in units pi/n.
for side in range(2,34,2):
 vals=[abs(k) for k in range(1-side,side,2)]
 for a in range(1,side+1):
  count=sum(k<=a for k in vals)**4
  assert count<= (a+2)**4
  n+=1
 # upper bound of real inverse moment in integer units after scaling (pi suppressed)
 # sum |p|^-2 <= n² sum ||k||inf^-2; shell exact max count
 prev=0; total=F(0)
 for a in range(1,side,2):
  count=sum(k<=a for k in vals)**4
  total+=F(count-prev,a*a);prev=count
 assert F(side)**-2*total<16
 n+=1
# Exact ordinary one-copy box convolution identity with different ratios.
for L,M in product((3,5,7,9),repeat=2):
 z=[(M*x+y) for x in range(-(L//2),L//2+1) for y in range(-(M//2),M//2+1)]
 assert sorted(z)==list(range(-(L*M//2),L*M//2+1))
 n+=1
print(n,'exact thermal shell and centered filter integer diagnostics; PASS')
