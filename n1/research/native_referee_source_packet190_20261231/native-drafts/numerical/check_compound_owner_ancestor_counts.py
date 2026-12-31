from itertools import product
from random import Random
R=Random(432)
def hard(k,n):return ((k+2*n-1)//2)%n
def shiftparent(x,n,m,L,cutN,cutM):
 raw=(x-cutN-1)%n
 return (((raw+(L-1)//2)//L)+cutM+1)%m
checks=0
for m in range(1,6):
 for L in (1,3,5):
  n=m*L
  for a,b in product(range(n),range(m)):
   counts=[0]*m
   for k in range(2*n):
    x=hard(k,n);off=0 if k%2 else 1
    assert (2*x+1+off)%(2*n)==k
    p=shiftparent(x,n,m,L,a,b);counts[p]+=1
   assert counts==[2*L]*m and (2*L)**4==16*L**4
   checks+=1
print('PASS',checks,'literal shifted hard-two/ordinary parent 2L per coordinate, 16 L^4 per physical root')
