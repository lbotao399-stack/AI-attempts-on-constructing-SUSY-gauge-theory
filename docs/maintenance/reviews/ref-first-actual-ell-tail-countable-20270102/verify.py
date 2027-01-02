from fractions import Fraction as F
from itertools import product
n=0
for m in range(1,8):
 for signs in product((-1,0,1),repeat=m):
  a=[F(x,i+2) for i,x in enumerate(signs)]
  for cutoff in range(m+1):
   S=set(range(cutoff))
   full=sum(a,F(0))**2/2
   cut=sum((a[i] for i in S),F(0))**2/2
   tail=sum((a[i]*a[j]/2 for i,j in product(range(m),repeat=2) if i not in S or j not in S),F(0))
   assert full-cut==tail
   n+=1
for N in range(2,8):
 q=[-N,0,N]
 a=[F(1,5),F(1,7),F(-1,11)]
 assert len({k%N for k in q})==1
 assert (sum(a,F(0))**2-a[1]**2)/2 == sum((a[i]*a[j]/2 for i,j in product(range(3),repeat=2) if i!=1 or j!=1),F(0))
print(f'exact finite ordered-tail pair square identities {n}, plus periodic collision family')
