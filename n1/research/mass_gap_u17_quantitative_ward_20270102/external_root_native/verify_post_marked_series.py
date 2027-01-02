from fractions import Fraction as Q
from itertools import product
from math import factorial
import random
rng=random.Random(20270102)
def pmul(a,b,k):
 return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(k+1)]
for _ in range(100):
 k=3; q=Q(rng.randint(1,4),10); r=Q(rng.randint(1,5),20)
 # normalized derivatives with independent actual coefficients, all
 # unmarked residuals bounded q, all marked residuals finite C r^j
 A=[Q(rng.randint(1,3))]+[Q(rng.randint(1,3))*r**j for j in range(1,k+1)]
 E=[q]+[Q(rng.randint(1,3))*r**j for j in range(1,k+1)]
 for m in range(8):
  coeff=A[:]
  for i in range(m): coeff=pmul(coeff,E,k)
  for j in range(k+1):
   v=Q(0)
   for alloc in product(range(j+1),repeat=m+1):
    if sum(alloc)!=j:continue
    term=A[alloc[0]]
    for e in alloc[1:]:term*=E[e]
    v+=term
   assert coeff[j]==v
   assert coeff[j] <= (Q(3)**(j+1))*(1+m)**j*q**max(0,m-j)*r**j
print("PASS 100 exact rational marked Neumann coefficient allocations and derivative envelope (through grade 3).")
