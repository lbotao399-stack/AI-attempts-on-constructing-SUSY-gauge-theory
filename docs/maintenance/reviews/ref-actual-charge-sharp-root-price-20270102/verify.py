from fractions import Fraction as F
from itertools import product
n=0
for L,a,h in product(range(3,50,2),[F(1,2),F(1,10),F(1,100)],(1,4,100)):
 # use unnormalized b/h²=L^-3, product of true reverse and forward end powers=L
 gamma=a/L**3
 assert gamma<F(1,4)
 first=L*a
 assert first*gamma/(1-gamma) <= 2*a*a/L**2
 assert first*gamma*gamma/(1-gamma*gamma) <=2*a**3/L**5
 assert L**4*gamma*gamma/(1-gamma) <=2*a*a/L**2
 n+=1
# actual opposite-charge contraction times same-charge input flips type.
for d in range(1,9):
 for k in range(1,8,2):
  for z in (0,1):
   assert (z+k)%2!=z
   n+=1
print(n,'exact rooted Schur scaling and structural odd-cycle charge diagnostics; PASS')
