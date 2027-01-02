from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random
r=Random(20270102);cnt=0
# Original factor order and shared simplex (left/right same time).
# Integrate from earliest time to latest: exact power-recursion.
def simplex(exps):
 D=F(1);tot=0
 for a in exps:tot+=a+1;D/=tot
 return D
for order in range(1,6):
 for ad in product(range(3),repeat=order):
  assert simplex(ad)==F(1, __import__('math').prod(sum(ad[:j])+j for j in range(1,order+1)));cnt+=1
# Finite exact Fock CAR ad checks [xy,z] = x{y,z}-{x,z}y
m=3;N=1<<m
def E(op):
 p,creation=op
 D={}
 for x in range(N):
  occ=(x>>p)&1
  if creation==occ:continue
  y=x^(1<<p)
  D[y,x]=(-1)**((x&((1<<p)-1)).bit_count())
 return D
def mm(A,B):
 C={}
 for (i,j),a in A.items():
  for (k,l),b in B.items():
   if j==k:C[i,l]=C.get((i,l),0)+a*b
 return {k:v for k,v in C.items() if v}
def add(A,B,s=1):
 C=dict(A)
 for k,v in B.items():C[k]=C.get(k,0)+s*v
 return {k:v for k,v in C.items() if v}
def scale(A,c):return {k:v*c for k,v in A.items() if v*c}
ops=list(product(range(m),[False,True]))
for x,y,z in product(ops,repeat=3):
 X,Y,Z=map(E,(x,y,z))
 pair=lambda a,b:int(a[0]==b[0] and a[1]!=b[1])
 assert add(mm(mm(X,Y),Z),mm(Z,mm(X,Y)),-1)==add(scale(X,pair(y,z)),scale(Y,-pair(x,z)));cnt+=1
# Exact raw hard-two hybrids: a single group per changed whole
# 2x2 tile / retained edge, otherwise raw=reference.
n=8;sites=list(product(range(n),repeat=2))
raw={(x,i):F(r.randrange(1,10),11) for x in sites for i in range(2)}
reg={};star=dict(raw)
for x in [(1,1),(5,5)]:
 g=len(reg)
 for i in range(2):reg[x,i]=g;star[x,i]=raw[x,i]*2
groups=sorted(set(reg.values()))
idx={g:j for j,g in enumerate(groups)}
def hybrid(k):
 return {e:raw[e] if e in reg and idx[reg[e]]<k else star[e] for e in raw}
assert hybrid(0)==star and hybrid(len(groups))==raw;cnt+=2
def step(x,i,a=1):return tuple((v+(k==i)*a)%n for k,v in enumerate(x))
def child(x,i):
 y=tuple((2*a+1)%n for a in x)
 return ((y,i),(step(y,i),i))
def V(U,x,i):a,b=child(x,i);return U[a]*U[b]
for k in range(len(groups)):
 A,B=hybrid(k),hybrid(k+1)
 for x in product(range(n//2),repeat=2):
  for i in range(2):
   deps=child(x,i)
   if all(e not in reg or idx[reg[e]]!=k for e in deps):assert V(A,x,i)==V(B,x,i)
   assert V(A,x,i) in (V(star,x,i),V(raw,x,i));cnt+=1
# finite ordered list enumeration retains repeated labels and
# one empty list; shared order counts by actual term cardinal.
labels=range(3)
K=[u for d in range(4) for u in product(labels,repeat=d)]
assert len(K)==1+3+9+27 and K.count(())==1 and (1,1,1) in K
# Unit terminal identity at every endpoint, even when off-diagonal
# coefficient zero. Each positive ordered power adds one
# intermediate spin-site label, not only numerically admissible.
S=range(3)
def power_labels(n):
 if n==0:return [()]
 return [(l,w) for l in S for w in power_labels(n-1)]
for j in range(4):
 assert len(power_labels(j))==len(S)**j;cnt+=1
k=3;B=2
sig=[(l,j,r,d,t,m) for l in S for j in range(B+1) for r in range(k)
     for m in S for d in power_labels(j) for t in power_labels(r)]
assert len(sig)==len(S)**2*sum(len(S)**(j+r) for j in range(B+1) for r in range(k))
assert len({('P',u) for u in sig}|{('I',())})==1+len(sig)
cnt+=2
print('PASS',cnt,'ordered simplex, exact CAR, raw startup hybrid direction and read-hit checks')
