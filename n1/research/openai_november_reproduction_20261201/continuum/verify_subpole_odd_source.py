from fractions import Fraction as Q
from itertools import product

def all_pairings(items):
 if not items:
  yield ()
  return
 a=items[0]
 for i,b in enumerate(items[1:],1):
  for tail in all_pairings(items[1:i]+items[i+1:]):
   yield ((a,b),)+tail

pairs=0
for m in range(2,6):
 for deg in product(range(4),repeat=m):
  if not 2<=sum(deg)<=8 or sum(deg)%2 or not any(x%2 for x in deg):
   continue
  labels=tuple(c for c,d in enumerate(deg) for _ in range(d))
  for p in all_pairings(labels):
   assert any(i!=j for i,j in p)
   pairs+=1

hop=0
for n in range(5,16):
 for start in range(n):
  for y in range(n):
   f=lambda x:min((x-start)%n,(start-x)%n)
   for x in ((y+1)%n,(y-1)%n):
    assert abs(f(x)-f(y))<=1
    assert abs(Q(33,32)**(f(x)-f(y))-1)<=Q(1,32)
    hop+=1
print(f'{pairs} odd-slot pairing checks; {hop} weighted torus hop checks (including seams)')
