from itertools import permutations,product
from fractions import Fraction as Q
from math import factorial
import random
rng=random.Random(71)
n=0
for N in (4,5,8):
 for h,s in product(permutations(range(2)),product((-1,1),repeat=2)):
  def H(x):
   y=[0,0]
   for i in range(2):y[h[i]]=s[i]*x[i]%N
   return tuple(y)
  def inv(t):return tuple(s[i]*t[h[i]]%N for i in range(2))
  for x,t in product(product(range(N),repeat=2),repeat=2):
   u=tuple(rng.randrange(-2,3)for _ in x)
   o=tuple((x[i]-inv(t)[i]+u[i])%N for i in range(2))
   z=tuple((o[i]-u[i]+inv(t)[i])%N for i in range(2))
   assert z==x
   assert tuple((a+b)%N for a,b in zip(H(tuple(o[i]-u[i]for i in range(2))),t))==H(x)
   n+=1
# EGF split/merge equality, through degree6 under arbitrary finite coefficient values.
def conv(a,b,d):
 return [sum(a[j]*b[i-j]for j in range(i+1))for i in range(d+1)]
def exp(a,d):return [a**i/factorial(i)for i in range(d+1)]
for _ in range(100):
 d=6;A=Q(rng.randrange(-7,8),5);B=Q(rng.randrange(-7,8),5);a=rng.randrange(2);b=rng.randrange(2)
 m=Q(a)*A-Q(b)*B
 old=conv(exp(a*A,d),exp(-b*B,d),d)
 assert old==exp(m,d)
 # Arbitrary normalized redundant translations linear split BEFORE numbering.
 V=[Q(1,3),Q(1,3),Q(1,3)]
 E=exp(Q(0),d)
 for w in V:E=conv(E,exp(w*m,d),d)
 assert E==old
 n+=1
print("PASS",n,"exact inverse translation geometry and scalar original-divisor regroup checks")
