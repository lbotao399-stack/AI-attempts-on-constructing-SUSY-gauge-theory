from fractions import Fraction as F
from itertools import product
from random import Random
from functools import lru_cache
from math import factorial
rng=Random(165501)
# physical four directed face edges in actual coarse/fine indexing N=1..10
cases=0; wrap=0
for N in range(1,11):
 for x in product(range(N),repeat=4):
  root=tuple(2*t+1 for t in x)
  for rho,sigma in product(range(4),repeat=2):
   if rho==sigma:continue
   def shift(axis):return tuple((z+(i==axis))%(2*N) for i,z in enumerate(root))
   reads=((root,rho),(shift(rho),sigma),(root,sigma),(shift(sigma),rho))
   assert len(set(reads))==4
   # any second edge is even in its own direction and odd in others
   assert all(y[i]%2==1 for y,i in reads)
   wrap+=root[rho]==2*N-1 or root[sigma]==2*N-1
   cases+=1
# Q8 exact group (subset SU2) noncommuting plaquette order. Diagonal cancels.
G=list(product((-1,1),range(4)))
def mul(x,y):
 s,a=x;t,b=y
 if a==0:return(s*t,b)
 if b==0:return(s*t,a)
 if a==b:return(-s*t,0)
 return (s*t*(1 if (a,b) in ((1,2),(2,3),(3,1)) else -1),6-a-b)
def inv(x):return (x[0] if x[1]==0 else -x[0],x[1])
mut=0
for a,b,c,d in product(G,repeat=4):
 p=mul(mul(a,b),inv(mul(c,d)))
 assert p==mul(mul(mul(a,b),inv(d)),inv(c))
 mut+=p!=mul(mul(mul(a,b),inv(c)),inv(d))
 assert mul(mul(a,b),inv(mul(a,b)))==(1,0)
assert mut>0
# independent set partition generator on POSITIONS, not physical mark identities
@lru_cache(None)
def parts(n):
 if n==0:return ((),)
 out=[]
 for P in parts(n-1):
  out.append(P+((n-1,),))
  for i in range(len(P)):
   out.append(P[:i]+(P[i]+(n-1,),)+P[i+1:])
 return tuple(out)
# scalar q0,q1 coupled by positive weights, q2=1 constant; q3 signed.
r=list(product([0,1],repeat=2)); tests=0; cons=0; zeros=0; wrong=0
for t in range(140):
 w=[0]*4 if t%7==0 else [rng.randrange(1,8) for _ in r]
 if t==1:w=[1,1,1,3]
 W=sum(w)
 marks=[(F(x),F(y),F(1),F(x-y)) for x,y in r]
 @lru_cache(None)
 def A(I):
  z=F(0)
  for p,v in zip(w,marks):
   prod=F(p)
   for i in I:prod*=v[i]
   z+=prod
  return z
 @lru_cache(None)
 def M(I):return A(I)/W if W else F(not I)
 @lru_cache(None)
 def K(I):
  if not I:return F(0)
  z=F(0)
  for P in parts(len(I)):
   s=F((-1)**(len(P)-1)*factorial(len(P)-1))
   for B in P:s*=M(tuple(I[j] for j in B))
   z+=s
  return z
 if t==1:assert K((0,1))==F(1,18)
 for _ in range(45):
  I=tuple(rng.randrange(4) for _ in range(rng.randrange(0,7)))
  z=F(0)
  for P in parts(len(I)):
   s=F(1)
   for B in P:s*=K(tuple(I[j] for j in B))
   z+=s
  assert z==M(I) and W*z==A(I)
  if not W: assert K(I)==0;zeros+=1
  if len(I)>1 and 2 in I:assert K(I)==0;cons+=1
  if len(I)==2 and I[0]!=2 and I[1]!=2 and K(I):wrong+=1
  tests+=1
print(f'PASS {cases} oriented actual faces N1..10 incl {wrap} wraps; every literal read held')
print(f'PASS 4096 Q8 plaquettes, {mut} wrong noncommuting inverse order mutations rejected')
print(f'PASS {tests} positional marked words repeated identities incl {cons} constant-factor cancellations and {zeros} zero fibers; {wrong} naive independent covariance mutations; exact positive control 1/18')
