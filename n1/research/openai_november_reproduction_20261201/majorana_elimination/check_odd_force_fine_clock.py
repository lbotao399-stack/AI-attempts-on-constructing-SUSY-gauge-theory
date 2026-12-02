"""Finite exact check of the log-convex two-clock extrapolator and exponents."""
from fractions import Fraction as F
from random import Random
rng=Random(6)
checks=0
for N in (36,48,72,96):
 for R in (2,3,5):
  t=N//3
  for _ in range(16):
   x=[F(rng.randint(1,12),12) for i in range(6)]
   w=[F(rng.randint(1,12),9) for i in range(6)]
   def H(j): return sum(a*(b**j+b**(N-j)) for a,b in zip(w,x))
   assert H(t)**R*H(R)**(t-2*R)>=H(2*R)**(t-R)
   checks+=1
for den in range(67,153):
 eta=F(1,den)
 assert 11*eta < F(1,6)
 assert eta < F(1,6)
 checks+=2
print(f"{checks} exact reflected-clock and exponent checks passed")
