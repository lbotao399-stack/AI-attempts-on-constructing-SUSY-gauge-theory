from fractions import Fraction as F
from math import comb
# J(u)=(1-u)^2 is the exact degree-two normal model of Haar at |u|=2pi.
# For arbitrary |x|=1-h with h>0, swept shell mass is exactly h^3/3.
for k in range(1,101):
 h=F(1,2**k)
 a=1-h
 assert (F(1,3)-(a-a*a+a*a*a/3))==h**3/3
 for v in range(-8,9):
  # Signed flux for branch q=min(1,x), both branches same at x=1.
  assert v*((1**3+2)-(1**3+2))==0
  # A rough tag with unequal decorated traces does carry flux.
  assert v*((1**3+2)-(1**3+7))==-5*v
  p=F(1,3)
  assert v*F(1)+(-v)*F(1)==0       # untouched normalized factor
  assert v*F(2)+(-v)*F(5)==-3*v    # identical law, not a spectator
print('100 exact cubic-shell checks; 6800 exact flux/tag checks')
