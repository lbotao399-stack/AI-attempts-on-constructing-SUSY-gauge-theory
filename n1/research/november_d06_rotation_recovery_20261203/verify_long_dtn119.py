"""R119 finite exact regressions.  No Monte Carlo, float tolerances, or physical theorem axioms."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from hashlib import sha1
from pathlib import Path
import itertools

ROOT=Path(__file__).resolve().parents[1]
pins={'r118_research/twocut118.md':'088349c41de0ce0723df2b5333bb0367c78a1885',
      'r118_research/outer118.md':'4f90a30ac9fc5f071d2188bc190eb44a8f000add',
      'r118_research/literal_tail118.md':'1d9ccb18d5b4af6cdc54680daa4935c7cf584c08',
      'r116_research/transported_pair116.md':'ca84378feed30c35f6995d96c298eac4b2a6270a'}
for p,want in pins.items():
 data=(ROOT/p).read_bytes(); assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==want
# M=(power(t),power(x),power(y),power(z)), canonical on unit sphere (t degree 0 or 1)
zero=(0,)*4
def add(M,i,v=1):
 r=list(M); r[i]+=v; return tuple(r)
@lru_cache(None)
def reduce(M):
 if M[0]<2: return {M:1}
 u=add(M,0,-2); out=defaultdict(int,reduce(u))
 for i in range(1,4):
  for w,k in reduce(add(u,i,2)).items():out[w]-=k
 return {w:k for w,k in out.items() if k}
def eps(i,j,k):
 if len({i,j,k})!=3:return 0
 return 1 if (i,j,k) in [(1,2,3),(2,3,1),(3,1,2)] else -1
@lru_cache(None)
def jet(i,M):
 # Twice the left derivative. Convention of R116 D_i u_b.
 out=defaultdict(int)
 for j,n in enumerate(M):
  if not n:continue
  U=add(M,j,-1)
  opts=[(i,-1)] if j==0 else ([(0,1)] if i==j else [(k,eps(i,k,j)) for k in range(1,4) if eps(i,k,j)])
  for q,v in opts:
   for m,k in reduce(add(U,q)).items():out[m]+=n*v*k
 return {m:k for m,k in out.items() if k}
@lru_cache(None)
def branches(M):
 n=sum(M[1:]); eps0=M[0]
 if n==0:return {(0,0)}
 i=next(i for i in range(1,4) if M[i]); P=add(M,i,-1)
 out={(h+1,c) for h,c in branches(P)}
 for Q in jet(i,P):
  assert sum(Q)<sum(M) and sum(Q[1:])>=n-2
  out.update((h,c+1) for h,c in branches(Q))
 assert all(h+2*c>=n and h+c<=n+eps0 for h,c in out)
 return out
T=0
for M in itertools.product(range(2),range(10),range(10),range(10)):
 if sum(M)<=13: T+=len(branches(M))
def der(P,i,b):
 # 2D_i(Pk)/k on canonical polynomials with scalar beta=b
 o=defaultdict(F)
 for m,v in P.items():
  for q,k in jet(i,m).items():o[q]+=v*k
  for q,k in reduce(add(m,i)).items():o[q]-=b*v*k
 return {q:k for q,k in o.items() if k}
@lru_cache(None)
def reduction(M,b):
 n=sum(M[1:])
 if not n:return {((),M[0]):F(1)}
 i=next(i for i in range(1,4) if M[i]); P=add(M,i,-1)
 o=defaultdict(F)
 for (w,t),v in reduction(P,b).items():o[((i,)+w,t)]-=v/b
 for Q,k in jet(i,P).items():
  for tag,v in reduction(Q,b).items():o[tag]+=k*v/b
 return {q:k for q,k in o.items() if k}
@lru_cache(None)
def recon(word,t,b):
 if not word:return {add(zero,0,t):F(1)}
 return der(recon(word[1:],t,b),word[0],b)
N=0
for M in itertools.product(range(2),range(5),range(5),range(5)):
 if sum(M)>6:continue
 for b in (F(5,2),F(7)):
  P=defaultdict(F)
  for (w,t),v in reduction(M,b).items():
   for m,k in recon(w,t,b).items():P[m]+=v*k
  assert {m:k for m,k in P.items() if k}=={M:F(1)}
  N+=1
# Termwise even and odd summation and finite exact combinatorial upper bounds.
for k in range(1,240):
 assert factorial(k//2)**2<=factorial(k)
 assert k**k<=3**k*factorial(k)     # e upper approximated by 3
count=0
for l in range(1,230):
 for ma in range(0,60):
  for mb in (0,1,ma//2,ma,2*ma):
   M=ma+mb; S=F(27,100)*l+F(39,10)*M
   if S<=60:
    assert F(335,100)*l*M/100<=F(48,100)*S
   if l>=4*M-6:
    delta=F(min(ma,mb),100)
    assert F(996,100)*delta*100-F(162,100)<=S
   count+=1
assert F(95,100)*F(43,100)*8>3
assert F(996,100)*F(38,1000)>F(3,8)
print('PASS: 4 local source blobs; %d priced jet leaf types; %d exact canonical polynomial reconstructions; 239 factorial bounds; %d shape tests'%(T,N,count))

h=(0,0,0,4,16,44,256,748,4208,14152,77264,275624,1489904,5571268,29819200,115626460,614070128,2449014496,12926196272,52731211420,276913439840,1150785821100,6017803720336,25398370555648,132343439019216,565922843773368,2939892456206064,12713396484360016)
q0=F(1367,10000);s0=F(13669,100000)
assert s0/(1+5*s0*s0)>F(1,8) and s0<q0
q=F(37,200)
assert sum(q**i*c for i,c in enumerate(h,1))==F(30450936466361887014075798233067778755298636336318370667450621,1677721600000000000000000000000000000000000000000000000000000000)
r=sum(q0**i*c for i,c in enumerate(h,1))+F(141948996,5**16)*(5*q0)**29/(1-5*q0)
assert 341*r<1<342*r
# Rational Taylor majorization gives exp[(3/8)/(2*.0322)]<341.
x=F(3,8)/(2*F(322,10000));t=F(1);z=t
for i in range(1,30):t*=x/i;z+=t
assert z+(t*x/30)/(1-x/31)<341
print('PASS exact improved q=.1367, lambda=341 return and .0322 sufficient-discard criterion (NOT an analytic cap)')
