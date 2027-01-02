from fractions import Fraction as F
from itertools import product
# exact centered raw-node parent carry and one-dimensional moment identity
n=0
for L in range(3,24,2):
 m=(L-1)//2
 for b,r in product(range(-4,5),range(-m,m+1)):
  a=L*b+r+m
  raw=2*a+1
  assert raw==L*(2*b+1)+2*r
  c=(2*r+m)//L
  s=2*r-L*c
  assert -1<=c<=1 and -m<=s<=m
  assert (raw+m)//L==2*b+1+c
  for x in range(a-12,a+13):
   k=(x-m+m)//L # quotient of x centered relative mid: x//L
   rx=x-m-L*k
   assert -m<=rx<=m
   assert F(k-b)+F(rx,L)==F(x-a+r,L)
   n+=1
# arbitrary signed weights preserve translated first moments exactly
n2=0
for L,r in [(3,-1),(5,2),(7,0),(9,-4)]:
 for k in product([F(-1),F(2),F(0)],repeat=4):
  xs=[-2,-1,0,3]; K=sum(k); M=sum(x*v for x,v in zip(xs,k))
  assert sum(F(x+r,L)*v for x,v in zip(xs,k))==F(M+r*K,L)
  n2+=1
print("PASS exact parent/residue checks",n,"signed moment checks",n2)
