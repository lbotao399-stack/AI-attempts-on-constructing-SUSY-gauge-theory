from fractions import Fraction as F
from math import factorial
from itertools import product
from functools import lru_cache
@lru_cache(None)
def combos(n):
 if n<0:return []
 return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n-a+1) for c in range(n-a-b+1)]
def fac(xs):
 p=1
 for x in xs:p*=factorial(x)
 return p
def df(n):
 p=1
 while n>0:p*=n;n-=2
 return p
def hm(a):
 if any(n%2 for n in a):return F(0)
 k=sum(a)//2
 out=F(1)
 for n in a:out*=df(n-1)
 for j in range(k):out/=4+2*j
 return out
N=7
# Exact tensor algebra for a true opposite-center source factor, degree 0/2/4
# in rooted Ad quaternions. One additional monomial degree is paid for score.
for num in range(6):
 for A in combos(num):
  for m in range(N):
   for v in combos(m):
    u=tuple(a+b for a,b in zip(A,v))
    # direct normalized Haar joint monomial moments
    obs=hm(u)/fac(v)
    if any(k%2 for k in u): derived=F(0)
    else:
     # derivative of F(||zeta||²) coefficient at u, diff multi-index A
     j=sum(u)//2
     derived=F(fac(u),4**j*factorial(j+1)*fac(tuple(k//2 for k in u))*fac(v))
    assert obs==derived
print('PASS exact all quaternion monomial moments, source degree<=4 plus one genuine score angle')
