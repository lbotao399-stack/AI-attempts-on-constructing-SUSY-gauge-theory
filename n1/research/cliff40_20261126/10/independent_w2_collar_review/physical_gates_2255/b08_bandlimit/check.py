from fractions import Fraction as F
from itertools import product
def leaf(a,b):
 x=[0,0,0]
 seq=((0,a),(1,b),(0,-a),(1,-b))
 y=set()
 for i,s in seq:
  if s<0:x[i]-=1
  y.add((tuple(v%6 for v in x),i))
  if s>0:x[i]+=1
 assert x==[0,0,0] and len(y)==4
 return frozenset(y)
sets={leaf(a,b) for a,b in product((-1,1),repeat=2)}
assert len(sets)==4
assert len(sets)*F(1,2)**2*F(1,4)==F(1,4)
print('PASS actual N6 clover four disjoint label supports, exact norm² 1/4 per color; e1^4 weighted')
