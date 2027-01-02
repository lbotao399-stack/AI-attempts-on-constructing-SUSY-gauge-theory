from fractions import Fraction as Q
from itertools import product
from math import factorial
# Exact positivity product factors, zero local source allowed.
n=0
for a in product([Q(0),Q(1,3),Q(2)],repeat=5):
 for slack in product([Q(0),Q(1,2)],repeat=5):
  b=[x+y for x,y in zip(a,slack)]
  from math import prod
  assert prod(a)<=prod(b)
  n+=1
# one copy divisor and a finite multiset branch sum, no
# duplicate per-variant or per-role factorial.
for m in range(7):
 a=[Q(1,7),Q(2,5),Q(0)]
 lhs=sum(prod(x) for x in product(a,repeat=m))/factorial(m)
 assert lhs==sum(a)**m/factorial(m)
 n+=1
# two one-copy variants sharing event: numeric factors
# retained; tail prefactor paid once.
for x,y,t in product([Q(0),Q(1,3),Q(1)],repeat=3):
 p=[x,y];assert prod(p)*t<=prod(p)
 n+=1
print("PASS",n,"exact aggregate factor, copy quotient and shared-event checks")
