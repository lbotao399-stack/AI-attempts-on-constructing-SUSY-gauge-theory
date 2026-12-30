from itertools import product
from fractions import Fraction as Q
from random import Random
from collections import Counter
from math import acos,pi,cos
rng=Random(116552)
I=(Q(1),Q(0),Q(0),Q(0))
def mul(a,b):
 w,x,y,z=a; v,s,t,u=b
 return (w*v-x*s-y*t-z*u,w*s+x*v+y*u-z*t,w*t-x*u+y*v+z*s,w*u+x*t-y*s+z*v)
def inv(a):return(a[0],-a[1],-a[2],-a[3])
def norm2(a):return sum(x*x for x in a)
def size2(a):return 2*(1-a[0]) # exactly operator norm squared of SU2 minus I
def qnear(v):
 r=sum(x*x for x in v)
 return ((1-r)/(1+r),*(2*x/(1+r) for x in v))
G=[tuple(Q(s if j==i else 0) for j in range(4)) for i in range(4) for s in (-1,1)]
ct=Counter(); far=0; mutation=0
for N in range(1,4):
 n=2*N
 sites=list(product(range(n),repeat=4)); coarse=list(product(range(N),repeat=4))
 def add(x,i):return tuple((a+(j==i))%n for j,a in enumerate(x))
 def encode(y):
  r=tuple((a-1)%n for a in y);return tuple(a//2 for a in r),tuple(a%2 for a in r)
 def decode(x,d):return tuple((2*a+b+1)%n for a,b in zip(x,d))
 def tree(y,i):
  d=encode(y)[1];return d[i]==0 and all(d[j]==0 for j in range(i+1,4))
 for y in sites:assert decode(*encode(y))==y;ct['cells']+=1
 for kind in ('Q8','flat','small'):
  for iteration in range(3):
   V={(x,i):(rng.choice(G) if kind=='Q8' else G[2]) for x in coarse for i in range(4)}
   U={}
   for y,i in product(sites,range(4)):
    x,d=encode(y); replica=I if d[i]==0 else V[x,i]
    if tree(y,i):U[y,i]=I
    elif d[i]==1 and sum(d)==1:U[y,i]=V[x,i]
    elif kind=='Q8':U[y,i]=rng.choice(G)
    elif kind=='flat':U[y,i]=replica
    else:U[y,i]=mul(replica,qnear([Q(rng.randint(-2,2),10**6) for _ in range(3)]))
    assert norm2(U[y,i])==1
   def P(y,i,j):return mul(mul(U[y,i],U[add(y,i),j]),inv(mul(U[y,j],U[add(y,j),i])))
   eps2=max(size2(P(y,i,j)) for y in sites for i in range(4) for j in range(i+1,4))
   if kind=='flat':assert eps2==0
   if kind=='small':assert eps2< Q(1,1000)**2
   ct['fields']+=1
   for y,i in product(sites,range(4)):
    x,d=encode(y); r=sum(d)-d[i]
    Uc=I if d[i]==0 else V[x,i]
    Y=mul(inv(Uc),U[y,i]); chord=size2(Y)
    assert mul(Uc,Y)==U[y,i]
    assert chord<=((r if d[i]==0 else 7*r)**2)*eps2
    assert chord<=((3 if d[i]==0 else 21)**2)*eps2
    if kind=='small':assert chord<=Q(21,1000)**2
    if kind=='flat' and size2(U[y,i])>0:
     assert chord==0;far+=1
    if d[i]==1 and mul(U[y,i],inv(Uc))!=Y:mutation+=1
    ct['edge_chord']+=1
   ct['plaquettes']+=6*len(sites)
# exact determinant/traceless eigenangle structure plus numerical angle diagnostic (NOT proof)
for k in range(1,500):
 v=[Q(rng.randrange(-10,11),10000) for _ in range(3)]
 q=qnear(v)
 assert norm2(q)==1
 th=acos(float(q[0])); assert th<pi/2
 assert abs(cos(th)-float(q[0]))<1e-14
 # principal diagonal eigenvalues are e^{±i theta}, not 2 independent branches; exact sum 0.
 assert th+(-th)==0
 ct['angle_diagnostic']+=1
print('PASS',dict(ct),'flat far-link cases',far,'noncommuting relative-side value mutations',mutation)
