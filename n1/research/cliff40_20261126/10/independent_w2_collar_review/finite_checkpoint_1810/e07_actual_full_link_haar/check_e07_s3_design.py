from fractions import Fraction as F
from itertools import product
from math import prod
def p(a,n):return prod(a+j for j in range(n))
W={1:F(1,21),2:F(4,105),3:F(9,280)}
deck=[(v,W[sum(x*x for x in v)])for v in product((-1,0,1),repeat=3)if v!=(0,0,0)]
assert len(deck)==26 and sum(w for _,w in deck)==1
for a in product(range(8),repeat=3):
 if sum(a)>7:continue
 if any(x%2 for x in a):continue # every coordinate has independent full deck sign pairing
 k=[x//2 for x in a]
 total=sum(w*F(prod(v[i]**a[i]for i in range(3)),sum(x*x for x in v)**sum(k))for v,w in deck)
 assert total==prod(p(F(1,2),n)for n in k)/p(F(3,2),sum(k))
print('PASS exact rational spherical moment design through degree 7')
