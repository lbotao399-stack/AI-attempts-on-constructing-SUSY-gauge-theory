from fractions import Fraction as F
from itertools import product
n=0
for L0,h,L,A,C in product((3,5,9),(1,2,100,100000),(3,9,27,81,243),(1,3,10),(1,2,6)):
 assert F(L0**4,L0**3)*F(h*h,h*h)==L0
 W=F(1,100)
 vout=2*W/(A*L)
 bound=F(4,3*L0)*vout
 assert C*bound+C*vout <= (2*C)*vout
 n+=1
# weighted adjacent and partial-sum factors exact
for N in range(2,50):
 for l in range(1,N):
  assert F(2**(N-l),2**(N-l-1))==2
  for s in range(l):
   assert F(2**(N-l),2**(N-s-1))<=1
   n+=1
print(n,'exact equal-slot mass scaling and reduced variable boundary weights; PASS')
