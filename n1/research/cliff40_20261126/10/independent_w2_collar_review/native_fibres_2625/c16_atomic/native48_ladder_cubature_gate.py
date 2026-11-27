from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
A=[]
for i in range(4):
 A.append((2,tuple(Q(j==i) for j in range(4))))
for i,j in combinations(range(4),2):
 A.append((4,tuple(Q(1,2) if k in (i,j) else Q(0) for k in range(4))))
A.append((16,(Q(1,4),)*4))
def mom(h):return sum(m*prod(a[i]**h[i] for i in range(4)) for m,a in A)/48
def exact(h):return prod(prod(Q(2*j+1,2) for j in range(t)) for t in h)/prod(range(2,2+sum(h)))
for h in product(range(4),repeat=4):
 if sum(h)<=3:assert mom(h)==exact(h),(h,mom(h),exact(h))
for h in ((4,0,0,0),(2,2,0,0),(1,1,1,1)):
 print(h,str(mom(h)),str(exact(h)),str(mom(h)-exact(h)))
assert abs(mom((4,0,0,0))-exact((4,0,0,0)))==Q(1,256)
