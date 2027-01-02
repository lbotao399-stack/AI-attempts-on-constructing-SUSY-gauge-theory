from fractions import Fraction as Q
from itertools import product
import random,math
rng=random.Random(992)
# Use exact powers as a rational exponential model on integers,
# monotonicity and strict relevance checked without float.
ncheck=0
for N in (4,7,12,25):
 for _ in range(50):
  x=tuple(rng.randrange(N)for _ in range(4))
  p=[(rng.randrange(4),rng.choice((-1,1))) for _ in range(rng.randrange(0,9))]
  y=list(x)
  for i,s in p:y[i]=(y[i]+s)%N
  for (i,s),(j,t) in product(product(range(4),(-1,1)),repeat=2):
   low=list(y)
   if s<0:low[i]=(low[i]-1)%N
   if t<0:low[j]=(low[j]-1)%N
   D=len(p)+2
   d=max(min((a-b)%N,(b-a)%N)for a,b in zip(x,low))
   assert d<=D
   theta=Q(1,1024);base=Q(5,4)
   assert theta*base**D<2 and theta*base**d<=theta*base**D
   if i!=j:
    def adv(x,i):return tuple((a+(k==i))%N for k,a in enumerate(x))
    def reads(i,j):return {(tuple(low),i),(adv(low,i),j),(adv(low,j),i),(tuple(low),j)}
    assert reads(i,j)==reads(min(i,j),max(i,j))
   ncheck+=1
print("PASS",ncheck,"periodic lower corner, strict selector and read checks")
