from fractions import Fraction as F
from itertools import permutations,product
from math import prod
zero=(F(0),F(0))
one=(F(1),F(0))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]+5*a[1]*b[1],a[1]*b[0]+a[0]*b[1])
def pw(a,n):
 r=one
 for _ in range(n):r=mul(r,a)
 return r
def avg(h):
 sm=zero
 for w,a in W:
  r=(F(w,120),F(0))
  for v,j in zip(a,h):r=mul(r,pw(v,j))
  sm=add(sm,r)
 return sm
def native(h):return prod(prod(F(2*j+1,2) for j in range(t)) for t in h)/prod(range(2,2+sum(h)))
W=[(2,tuple(one if j==i else zero for j in range(4))) for i in range(4)]
W.append((16,((F(1,4),F(0)),)*4))
sq=[zero,(F(1,4),0),(F(3,8),F(1,8)),(F(3,8),F(-1,8))]
for p in permutations(range(4)):
 if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0:
  W.append((8,tuple(sq[i] for i in p)))
assert sum(w for w,_ in W)==120
n=0
for h in product(range(6),repeat=4):
 if sum(h)<=5:assert avg(h)==(native(h),0),(h,avg(h),native(h));n+=1
p=(6,0,0,0)
assert avg(p)[0]-native(p)==F(1,4096)
print(n,'even monomials through degree 10; all odd parity moments vanish, hence degree 11')
print('first alias',p,avg(p)[0],native(p),avg(p)[0]-native(p))
