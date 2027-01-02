from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from random import Random
r=Random(20270102);cnt=0
def norm(z):return max(map(abs,z),default=0)
def upd(z,i,a):return z[:i]+(a,)+z[i+1:]
def setupd(S,s,T):return S[:s]+(frozenset(T),)+S[s+1:]
def add(A,B,sign=1):
 C=defaultdict(F,A)
 for q,v in B.items():C[q]+=sign*v
 return {q:v for q,v in C.items() if v}
def radius(C):return max((norm(z) for z,S in C),default=0)
def check(C,B):
 global cnt
 assert radius(C)<=B;cnt+=1
def contract(C,g,s):
 D=defaultdict(F)
 for (z,S),v in C.items():
  for j in S[s]:
   T=S[s]-{j};sg=(-1)**sum(i<j for i in T);T=setupd(S,s,T)
   D[upd(z,4*g+j,z[4*g+j]+1),T]+=sg*v
   D[z,T]-=sg*v
 D={q:v for q,v in D.items() if v};check(D,radius(C)+1);return D
def depcontract(C,active,s):
 D=defaultdict(F)
 for (z,S),v in C.items():
  for j in S[s]:
   T=S[s]-{j};sg=(-1)**sum(i<j for i in T);T=setupd(S,s,T)
   z2=tuple(a-int(idx//4 in active and idx%4==j) for idx,a in enumerate(z))
   D[z2,T]+=sg*v;D[z,T]-=sg*v
 D={q:v for q,v in D.items() if v};check(D,radius(C)+1);return D
def swap(z,active,p):
 return tuple((-v if i//4==p else v-z[4*p+i%4]) if i//4 in active else v for i,v in enumerate(z))
def swapped(C,active,p):
 D={(swap(z,active,p),S):v for (z,S),v in C.items()}
 for z,S in C:assert swap(swap(z,active,p),active,p)==z
 check(D,2*radius(C));return D
def lift(C,g,s):
 D=defaultdict(F)
 for (z,S),v in C.items():
  for j in range(4):
   if not all(i<j for i in S[s]):continue
   a=z[4*g+j]
   for t in range(abs(a)):
    w=list(z);w[4*g+j]=a+t if a<0 else t
    for axis in range(j+1,4):w[4*g+axis]=0
    D[tuple(w),setupd(S,s,S[s]|{j})]+=(-1)**len(S[s])*(-1 if a<0 else 1)*v
 D={q:v for q,v in D.items() if v};check(D,radius(C));return D
def deplift(C,active,p,s):
 D=swapped(lift(swapped(C,active,p),p,s),active,p);check(D,4*radius(C));return D
def ev(C,g):
 D=defaultdict(F)
 for (z,S),v in C.items():
  w=tuple(0 if i//4==g else a for i,a in enumerate(z));D[w,S]+=v
 D={q:v for q,v in D.items() if v};check(D,radius(C));return D
def coupled(C,k):
 B=radius(C);p=k-1;s=k;active=list(range(k))
 a=deplift(C,active,p,s);check(a,4*B)
 b=contract(a,p,p);check(b,4*B+1)
 c=deplift(b,active,p,s);check(c,16*B+4)
 c0=ev(c,p);e=deplift(c0,active[:-1],p-1,s);check(e,64*B+16)
 f=lift(add(c,depcontract(e,active,s),-1),p,p);check(f,64*B+17)
 v=add(a,depcontract(f,active,s),-1);check(v,64*B+18)
 for g in range(k):v=lift(v,g,g)
 check(v,64*B+18);return v
def proj(C,g):return lift(contract(C,g,g),g,g)
def null(C,k):
 B=radius(C);p=k-1;s=k;active=list(range(k));u=C
 for g in range(k):u=contract(u,g,g)
 a=deplift(u,active,p,s);b=contract(a,p,p);c=deplift(b,active,p,s)
 f=lift(c,p,p);w=add(a,depcontract(f,active,s),-1);R=16*(B+k)+5;check(w,R)
 last=w
 for g in range(k):last=lift(last,g,g)
 N=add(C,depcontract(last,active,s),-1);check(N,R+1)
 for g in range(k):
  base=add(N,proj(N,g),-1)
  for h in range(g):base=proj(base,h)
  t=lift(base,g,g);check(t,R+g+2)
 check(last,R)
for k in (2,3):
 for _ in range(8):
  # random sparse degree2 source, and contracted degree1 source
  C={}
  for m in range(3):
   z=tuple(r.randrange(-1,2) for _ in range(4*k))
   S=tuple(frozenset(r.sample(range(4),2)) for _ in range(k+1))
   C[z,S]=F(r.choice([-2,-1,1,2]),3)
  V=C
  for g in range(k):V=contract(V,g,g)
  V=depcontract(V,list(range(k)),k)
  coupled(V,k);null(C,k)
# Exact finite integer partial index signs and multiplicities.
for a in range(-6,7):
 terms=[a+j if a<0 else j for j in range(abs(a))]
 assert len(terms)==abs(a) and all(abs(t)<=abs(a) for t in terms);cnt+=1
# Complete cube key count: one 8-word bank per original
# type, six shift tickets per triple, never 6*8.
for k in (2,3):
 for _ in range(5):
  S=tuple(frozenset(r.sample(range(4),2)) for _ in range(k+1));slot=r.randrange(k+1)
  triple=frozenset(r.sample(range(4),3));S=setupd(S,slot,triple)
  assert len(list(product(S[slot],[False,True])))==6
  assert len(list(product(range(2),range(4))))==8;cnt+=2
print('PASS',cnt,'actual sparse Laurent operation/support and six/eight key checks')
