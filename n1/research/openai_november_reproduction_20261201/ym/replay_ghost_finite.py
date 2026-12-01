from fractions import Fraction as Q
from math import comb
def beta(a,b):
 return sum(((-1)**k*Q(comb(b,k),a+k+1) for k in range(b+1)),Q(0))
def logbeta(a,b):
 return -sum(((-1)**k*Q(comb(b,k),(a+k+1)**2) for k in range(b+1)),Q(0))
for a in range(12):
 for b in range(12):
  assert beta(a,b)==beta(b,a)
  assert logbeta(a+1,b)+logbeta(a,b+1)==logbeta(a,b)
m=beta(1,1); l=2*logbeta(1,1)
assert (m,l)==(Q(1,6),Q(-5,18))
A,B=m/2,m
assert (A,B,((-l+m)/2)/A,-l/B)==(Q(1,12),Q(1,6),Q(8,3),Q(5,3))
print("288 exact beta/log recurrences; ghost poles (1/12,1/6), finite constants (8/3,5/3)")
