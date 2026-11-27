from fractions import Fraction as F
from math import prod
from itertools import product
def poch(a,n):return prod(a+j for j in range(n))
D=[(v,sum(x*x for x in v))for v in product((-1,0,1),repeat=3)if sum(x*x for x in v)in (1,3)]
W={1:F(1,15),3:F(3,40)}
assert len(D)==14 and sum(W[k] for _,k in D)==1
for a in product(range(5),repeat=3):
 if sum(a)>4 or any(x%2 for x in a):continue
 u=[x//2 for x in a];m=sum(u)
 moment=sum(W[k]*F(prod(v[i]**a[i] for i in range(3)),k**m)for v,k in D)
 assert moment==prod(poch(F(1,2),j)for j in u)/poch(F(3,2),m)
print('PASS rational 14-node S2 design degree4 (odd moments exact by antipodes)')
