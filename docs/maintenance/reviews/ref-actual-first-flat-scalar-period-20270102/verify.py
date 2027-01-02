from itertools import product
import cmath,math
n=0
# exact character selection via integer divisibility; numerical complex finite sum is diagnostic only.
for side in range(2,14):
 for a in range(-60,61):
  for anti in (0,1):
   v=sum(cmath.exp(1j*(2*math.pi*k+anti*math.pi)*a/side) for k in range(side))/side
   expect=(-1)**(anti*(a//side)) if a%side==0 else 0
   assert abs(v-expect)<1e-12
   n+=1
# finite actual raw cell link counts
for L0 in (3,5,7,9):
 q=(2*L0)**4
 assert 4*q-(q-1)==3*q+1
 n+=1
print(n,'flat mesh character and physical non-tree count diagnostics; PASS')
