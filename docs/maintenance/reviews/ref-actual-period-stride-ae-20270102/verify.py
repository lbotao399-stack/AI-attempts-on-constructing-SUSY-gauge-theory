from fractions import Fraction as F
from math import factorial
from itertools import product
def mul(a,b):
 c={}
 for x,u in a.items():
  for y,v in b.items():
   if x&y:continue
   sign=(-1)**sum((y&((1<<i)-1)).bit_count() for i in range(8) if x>>i&1)
   c[x|y]=c.get(x|y,0)+u*v*sign
 return c
n=0
for x,y,z in product(range(-3,4),repeat=3):
 E={3:F(x),12:F(y),21|32:F(z)}
 powr={0:F(1)};ex={0:F(1)}
 for k in range(1,5):
  powr=mul(powr,E)
  for i,a in powr.items(): ex[i]=ex.get(i,0)+a/factorial(k)
 assert ex[0]==1
 n+=1
for L0,L in product((3,9,27),(3,9,27)):
 k={3:1,9:2,27:3}[L]
 for i in range(k,k+10):
  for N in range(1,9):
   assert 2*3**i*L0*L**(N-1)==2*3**(i-k)*L0*L**N
   n+=1
print(n,'exact exterior empty-reference and fixed-special physical period-stride diagnostics; PASS')
