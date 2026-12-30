"""Exact finite arithmetic for literal ratio32 shell bands and backwards mass amplification."""
from fractions import Fraction as F
from itertools import combinations
n=0
for R0 in [5,11,29,101]:
 for K in range(1,9):
  R=[R0*32**j for j in range(K+1)]
  for j in range(K):
   r=R[j];read=(r,12*r);surgery=(5*r,10*r);cut=(2*r,3*r);input_=(F(3,2)*r,F(7,2)*r)
   assert read[0]<=input_[0]<cut[0]<cut[1]<input_[1]<surgery[0]<surgery[1]<read[1]<R[j+1]
   if j: assert 12*R[j-1]<R[j]
  for good_count in range(K+1):
   for g in combinations(range(K),good_count):
    c=F(1,5); errors=[F(1,1000**(j+1)) for j in range(K)]
    # saturate maximum allowed backwards recursion; bad shells use monotonicity.
    m=F(1)
    for j in reversed(range(K)):
     if j in g:m=(m+errors[j])/(1+c)
    upper=(1+c)**(-good_count)+sum(errors)
    assert m<=upper
    n+=1
print(f"PASS {n} exact finite backward shell growth and literal ratio32 band checks")
