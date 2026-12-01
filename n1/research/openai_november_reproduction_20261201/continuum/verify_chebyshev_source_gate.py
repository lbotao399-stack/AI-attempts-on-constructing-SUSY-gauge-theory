from fractions import Fraction as Q
from itertools import product
from math import prod

def T(n,x):
 a,b=Q(1),x
 if n==0:return a
 for _ in range(n-1): a,b=b,2*x*b-a
 return b

count=0
for J in range(1,9):
 for L in (Q(1,4),Q(1,3),Q(1,2)):
  B=Q(1)
  z=lambda x:(B*B+L*L-2*x)/(B*B-L*L)
  r=lambda x:T(J,z(x))/T(J,z(0))
  assert r(0)==1
  for x in (Q(i,200) for i in range(201)):
   if x<=L*L: assert 0<=r(x)<=1
   else: assert abs(r(x))<=1/T(J,z(0))
   count+=1
  for s in product((Q(0),Q(1,5),Q(2,5),Q(1)),repeat=3):
   pf=prod(s)
   for h,sh in enumerate(s):
    w=prod(s[:h]+s[h+1:])
    q=(1-r(sh*sh))/(sh*sh) if sh else 0
    assert w==pf*sh*q+w*r(sh*sh)
    count+=1
print(f"{count} exact Chebyshev filter and undivided cofactor checks, including zero pairs")
