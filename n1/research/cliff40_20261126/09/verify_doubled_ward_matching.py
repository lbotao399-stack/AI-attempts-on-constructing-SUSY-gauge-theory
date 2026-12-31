#!/usr/bin/env python3
"""Exact rational exterior/matching checks, no floating estimates."""
from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from collections import defaultdict
from random import Random
rng=Random(1509)
def add(*ps):
 d=defaultdict(F)
 for p in ps:
  for k,v in p.items():d[k]+=v
 return {k:v for k,v in d.items() if v}
def scale(p,v):return {k:v*x for k,x in p.items() if v*x}
def mul(p,q):
 d=defaultdict(F)
 for a,x in p.items():
  for b,y in q.items():
   if not a&b:
    s=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
    d[a|b]+=s*x*y
 return {k:v for k,v in d.items() if v}
def E(v=1):return {0:F(v)} if v else {}
def var(i):return {1<<i:F(1)}
def mon(indices):
 p=E()
 for i in indices:p=mul(p,var(i))
 return p
def exp(p,k):
 assert 0 not in p
 o=x=E()
 for i in range(1,k+1):
  x=scale(mul(x,p),F(1,i)); o=add(o,x)
  if not x:break
 return o
def mm(A,B): return [[add(*(mul(a,b) for a,b in zip(row,col))) for col in zip(*B)] for row in A]
def plus(A,B):return [[add(a,b) for a,b in zip(row,col)] for row,col in zip(A,B)]
def scl(A,v):return [[scale(a,v) for a in row] for row in A]
def ident(n):return [[E(i==j) for j in range(n)] for i in range(n)]
def trans(A):return [list(c) for c in zip(*A)]
def pf(A):
 @lru_cache(None)
 def rec(I):
  if not I:return E()
  return add(*(scale(mul(A[I[0]][I[j]],rec(I[1:j]+I[j+1:])),(-1)**(j+1)) for j in range(1,len(I))))
 return rec(tuple(range(len(A))))
def quad(xs,A):
 return scale(add(*(mul(xs[i],mul(A[i][j],xs[j])) for i in range(len(xs)) for j in range(len(xs)))),F(-1,2))
def diag(P,n,e):
 mask=(1<<n)-1; d=defaultdict(F)
 for k,c in P.items():
  I=(k>>e)&mask;J=(k>>(e+n))&mask
  if I==J:
   m=I.bit_count()
   d[k&((1<<e)-1)]+=c*(-1)**(m*(m-1)//2)
 return {k:c for k,c in d.items() if c}
def run(n):
 e=6; p=[var(e+i) for i in range(n)]; v=[var(e+n+i) for i in range(n)]
 A=[[E() if False else E(0) for j in range(n)] for i in range(n)]
 G=[[E(0) for j in range(n)] for i in range(n)]
 for i in range(0,n,2):
  a=F(rng.randrange(1,6),rng.randrange(1,5));A[i][i+1]=E(a); A[i+1][i]=E(-a)
  G[i][i+1]=E(-1/a);G[i+1][i]=E(1/a)
 assert mm(A,G)==ident(n)
 D=[[{} for _ in range(n)] for _ in range(n)]
 for i,j in combinations(range(n),2):
  D[i][j]=add(*(scale(mon(ab),F(rng.randrange(-2,3),4)) for ab in combinations(range(4),2)))
  D[j][i]=scale(D[i][j],-1)
 j=[add(*(scale(var(a),F(rng.randrange(-2,3),3)) for a in range(6))) for _ in range(n)]
 P=mm(G,D); N=I=ident(n)
 for _ in range(1,4):
  I=scl(mm(I,P),-1);N=plus(N,I)
 assert mm(plus(ident(n),P),N)==ident(n)
 NG=mm(N,G);DN=mm(D,N)
 C=[a+b for a,b in zip(NG,N)]+[a+b for a,b in zip(scl(trans(N),-1),DN)]
 A2=[a+b for a,b in zip(D,scl(ident(n),-1))]+[a+b for a,b in zip(ident(n),G)]
 assert mm(A2,C)==ident(2*n)
 assert C==scl(trans(C),-1)
 mean=[r[0] for r in scl(mm(NG,[[x] for x in j]),-1)+scl(mm(D,mm(NG,[[x] for x in j])),-1)]
 ratio=scale(pf(plus(A,D)),1/pf(A)[0]); ref=mul(ratio,exp(quad(j,NG),e))
 L=exp(add(quad(p,D),quad([add(a,b) for a,b in zip(j,v)],G)),e+2*n)
 @lru_cache(None)
 def centered(I):
  if not I:return E()
  if len(I)%2:return {}
  return add(*(scale(mul(C[I[0]][I[h]],centered(I[1:h]+I[h+1:])),(-1)**(h+1)) for h in range(1,len(I))))
 def wwick(P):
  Q={}
  for mask,c in P.items():
   q={mask&((1<<e)-1):c}
   for i in range(2*n):
    if mask>>(e+i)&1:q=mul(q,add(var(e+i),mean[i]))
   Q=add(Q,q)
  return add(*(mul({mask&((1<<e)-1):c},centered(tuple(i for i in range(2*n) if mask>>(e+i)&1))) for mask,c in Q.items()))
 test=[E()]+[mon(I) for k in range(1,min(4,2*n)+1) for I in combinations(range(e,e+2*n),k)]
 for _ in range(20):
  test.append(add(*({rng.randrange(1<<(e+2*n)):F(rng.randrange(-3,4),5)} for _ in range(10))))
 for W in test:assert diag(mul(L,W),n,e)==mul(ref,wwick(W)),(n,W)
 return len(test)
total=sum(run(n) for n in (2,4) for _ in range(15))

# Port ownership geometry: independent option overcount and root bill at larger auxiliary weight.
cases=0
for _ in range(300):
 sites=range(6); ports=range(6); edges=defaultdict(list)
 for i in ports:
  edges[i].append((frozenset([i]),F(1,3)))
  for j in ports:
   if i!=j and rng.randrange(3)==0:
    edges[i].append((frozenset(range(min(i,j),max(i,j)+1)),F(rng.randrange(1,5),7)))
 S=max(1+sum(w for _,w in edges[i]) for i in ports);H=2*S
 B=max(sum(w for i in ports for y,w in edges[i] if x in y) for x in sites)
 vertices=[]
 for a in range(10):
  I=tuple(sorted(rng.sample(list(ports),rng.randrange(4))))
  Y=frozenset(I or [rng.randrange(6)])
  Y=frozenset(range(min(Y),max(Y)+1))
  vertices.append((Y,I,F(rng.randrange(1,5),5)))
 Gamma=max(sum(c*H**len(I) for Y,I,c in vertices if x in Y) for x in sites)
 roots=[F(0)]*6
 for Y,I,c in vertices:
  for choices in product(*([[(frozenset(),F(1))]+edges[i] for i in I])):
   Z=set(Y);w=c
   for Z1,v in choices:Z|=Z1;w*=v
   for x in Z:roots[x]+=w
 assert max(roots)<=Gamma*(1+B/H);cases+=1
print('PASS doubled exact signed Pf/Wick residuals=',total,'port-owned rooted charges=',cases)
# Split reference log into individual even exterior monomials; each has
# positive odd degree and its own Mayer price exactly its linear price.
for _ in range(100):
 terms=[scale(mon(rng.sample(range(8),2*rng.randrange(1,4))),F(rng.randrange(-3,4),5)) for _ in range(20)]
 Q=E()
 for t in terms:
  assert not mul(t,t)
  Q=mul(Q,add(E(),t))
 assert Q==exp(add(*terms),8)
print('PASS reference monomial exact product=100')
