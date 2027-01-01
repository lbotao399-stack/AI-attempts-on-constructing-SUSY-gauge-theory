from fractions import Fraction as Q
import random,itertools as it,math
rng=random.Random(981)
N=9;NX=5
def add(*ps):
 d={}
 for p in ps:
  for m,c in p.items():d[m]=d.get(m,0)+c
 return {m:c for m,c in d.items()if c}
def sc(p,c):return {m:c*v for m,v in p.items()if c*v}
def mul(p,q):
 d={}
 for a,c in p.items():
  for b,v in q.items():
   if a&b:continue
   n=sum((b&((1<<i)-1)).bit_count()for i in range(N)if a>>i&1)
   d[a|b]=d.get(a|b,0)+c*v*(-1)**n
 return {m:c for m,c in d.items()if c}
def der(p,i):return {m^(1<<i):c*(-1)**((m&((1<<i)-1)).bit_count())for m,c in p.items()if m>>i&1}
def pgen(a):
 return add(*[{x:rng.choice([-2,-1,1,2])}for x in rng.sample([x for x in range(1<<NX)if x.bit_count()%2==a],3)])
def exp(W):
 u={0:1};z=u
 for j in range(1,N-NX+1):
  u=sc(mul(u,W),Q(1,j));z=add(z,u)
 assert not mul(u,W)
 return z
for case in range(200):
 W=add(*[{x:rng.choice([-2,-1,1,2])}for x in rng.sample([x for x in range(1<<N)if x.bit_count()%2==0 and x>>NX],12)])
 V=[pgen(0)for _ in range(NX)];C={}
 for i,j in it.combinations(range(NX),2):
  v=pgen(1);C[i,j]=v;C[j,i]=sc(v,-1)
 def D(A):return add(*[mul(V[i],der(A,i))for i in range(NX)],*[mul(v,der(der(A,j),i))for(i,j),v in C.items()])
 dom=add(D(W),*[mul(v,mul(der(W,i),der(W,j)))for(i,j),v in C.items()])
 assert mul(exp(sc(W,-1)),D(exp(W)))==dom
print('exact even nilpotent source log identity PASS',200)
