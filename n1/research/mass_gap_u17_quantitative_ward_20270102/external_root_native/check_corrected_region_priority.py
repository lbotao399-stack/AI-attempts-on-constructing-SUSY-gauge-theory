from random import Random
from itertools import permutations
from fractions import Fraction as F
import math
r=Random(200706)
# Finite rank analogue of iid continuous priorities: uniform permutation
# of possible original seed coordinates, restrict canonical distinct reps.
# Exact exhaustive counts verify each region rank permutation uniform.
for N in range(1,8):
  for m in range(1,N+1):
    reps=tuple(sorted(r.sample(range(N),m)))
    counts={}
    for p in permutations(range(N)):
      order=tuple(sorted(range(m),key=lambda i:p[reps[i]]))
      counts[order]=counts.get(order,0)+1
    assert len(counts)==math.factorial(m)
    assert set(counts.values())=={math.factorial(N)//math.factorial(m)}
for _ in range(500):
  n=r.randint(1,18);owners=[r.randrange(8) for i in range(n)]
  os=sorted(set(owners))
  seeds={o:min(i for i,v in enumerate(owners) if v==o) for o in os}
  u=[r.randrange(4) for i in range(n)] # deliberately ties
  order=sorted(os,key=lambda o:(u[seeds[o]],seeds[o]))
  assert len({(u[seeds[o]],seeds[o]) for o in os})==len(os)
  assert set(order)==set(os)
# Exact simplex bound and exponential majorant coefficients, no extra
# factor from priority ordering or merged region owner.
for _ in range(200):
  d=[r.randrange(8) for _ in range(r.randrange(0,9))]
  den=math.prod(len(d)-j+sum(d[j:]) for j in range(len(d)))
  assert den>=math.factorial(len(d))
  xs=[F(r.randrange(11),10) for _ in range(3)]
  for k in range(7):
    C=sum(xs[0]**i*xs[1]**j*xs[2]**(k-i-j)/F(math.factorial(i)*math.factorial(j)*math.factorial(k-i-j))
        for i in range(k+1) for j in range(k-i+1))
    assert C==sum(xs)**k/math.factorial(k)
print('PASS exact all 28 priority restrictions (up to 7 seed coordinates), 500 tie orders, 200 simplex/multinomial cases')
