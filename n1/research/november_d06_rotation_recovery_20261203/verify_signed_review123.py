"""Independent AP cubic-gauge realization of the signed spatial word boundary.
Actual adjoint SO(3) link transports and endpoint coincidences, at finite depth only."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
N=4;x0=(3,1,2);D=tuple((k,s) for k in range(3) for s in [-1,1]);I=(1,0,0,0,1,0,0,0,1)
R=((1,0,0,0,0,-1,0,1,0),(0,0,1,0,1,0,-1,0,0),(0,-1,0,1,0,0,0,0,1))
zero=(0,)*9
def trans(A):return tuple(A[3*j+i] for i in range(3) for j in range(3))
def mm(A,B):return tuple(sum(A[3*i+k]*B[3*k+j] for k in range(3)) for i in range(3) for j in range(3))
def sm(c,A):return tuple(c*x for x in A)
def add(A,B):return tuple(x+y for x,y in zip(A,B))
def step(y,di,t):
 k,s=di;z=list(y);z[k]+=s;seam=z[k]<0 or z[k]>=N;z[k]%=N;z=tuple(z)
 a=y if s==1 else z;M=R[(sum((i+1)*a[i] for i in range(3))+k+t)%3]
 if s==-1:M=trans(M)
 return z,sm(-1 if seam else 1,M)
def path(w,t):
 y=x0;M=I
 for di in w:
  y,U=step(y,di,t);M=mm(M,U)
 return y,M
def inv(d):return (d[0],-d[1])
def kids(w):return [w+(d,) for d in D if not w or d!=inv(w[-1])]
lev=[[()]]
for i in range(4):lev.append([y for x in lev[-1] for y in kids(x)])
ws=sum(lev[:4],[]);K=F(1,8); # use a rational small NB root and its corresponding kappa
s=F(2,15);K=s/(1+5*s*s);rho=(1+5*s*s)/(1-s*s)
def delta(f,w):
 return f(w)-(K/s*f(w[:-1]) if w else 0)-K*s*sum(f(y) for y in kids(w))
def rs(w,t):
 y,M=path(w,t)
 q=1+sum((i+1)*(k+3)*(sign+2) for i,(k,sign) in enumerate(w))
 return y,M,q
for tc in range(2):
 for a in range(5):
  def f(w):
   if len(w)>3:return 0
   y,M,q=rs(w,tc);return (q+a*(1+y[0])+M[0]+2*M[5]+7*M[8])%7-3
  raw=defaultdict(lambda:zero);out=defaultdict(lambda:zero);pred=defaultdict(lambda:zero)
  for w in ws:
   y,M=path(w,tc);raw[y]=add(raw[y],sm(rho*s**len(w)*f(w),M))
  # Aggregate all path words terminating at same *actual* spatial/color fiber first.
  # Multiply the resulting true row by B with forward/backward seam-aware SU(2)-adjoint hops.
  for y,M in raw.items():
   out[y]=add(out[y],M)
   for di in D:
    z,H=step(y,di,tc);out[z]=add(out[z],sm(-K,mm(M,H)))
  for w in sum(lev,[]):
   y,M=path(w,tc);pred[y]=add(pred[y],sm(rho*s**len(w)*delta(f,w),M))
  assert all(out[y]==pred[y] for y in set(out)|set(pred))
# Two ends with a genuinely joint mask, original temporally transported color bond L,
# and endpoints contracted only after coherent word collection. Length two enough.
L=mm(R[0],R[1]); rows=[(w,*path(w,0)) for w in sum(lev[:3],[])]
cols=[(w,*path(w,1)) for w in sum(lev[:3],[])]
def f(w,v):
 if len(w)>2 or len(v)>2:return 0
 q=sum((p+1)*(i+4)*(n+2) for p,(i,n) in enumerate(w))
 h=sum((p+4)*(i+3)*(n+2) for p,(i,n) in enumerate(v))
 return int((q+2*h+q*h)%11 in (1,3,5))
raw=defaultdict(lambda:zero)
for w,x,U in rows:
 for v,y,V in cols:
  if f(w,v):raw[x,y]=add(raw[x,y],sm(rho**2*s**(len(w)+len(v)),mm(mm(trans(U),L),V)))
vb=lambda x,t:[(x,I)]+[(y,sm(-K,M)) for y,M in (step(x,d,t) for d in D)]
out=defaultdict(lambda:zero)
for (x,y),A in raw.items():
 for u,P in vb(x,0):
  for v,Q in vb(y,1):
   out[u,v]=add(out[u,v],mm(mm(trans(P),A),Q))
# Recompute from the separate universal-cover operators using integer kernel values under each mask.
wordlist=sum(lev[:4],[]);ps0={w:path(w,0) for w in wordlist};ps1={w:path(w,1) for w in wordlist}
from functools import lru_cache
@lru_cache(None)
def dg(w,v):return delta(lambda zz:f(w,zz),v)
pred=defaultdict(lambda:zero)
for w in wordlist:
 x,U=ps0[w];ul=mm(trans(U),L)
 for v in wordlist:
  df=delta(lambda ww:dg(ww,v),w)
  if df:
   y,V=ps1[v];pred[x,y]=add(pred[x,y],sm(rho*rho*s**(len(w)+len(v))*df,mm(ul,V)))
assert all(out[key]==pred[key] for key in set(out)|set(pred))
print(f'PASS: 10 exact AP/adjoint one-clock masked operators, two real clocks and {len(set(out)|set(pred))} collided ordered colored spatial endpoint pairs for a joint mask.')
