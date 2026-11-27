from fractions import Fraction as F
from itertools import product
N=36
one=(1,0,0,0);i=(0,1,0,0);k=(0,0,0,1)
def qmul(a,b):
 t,x,y,z=a;u,v,w,h=b
 return (t*u-x*v-y*w-z*h,t*v+x*u+y*h-z*w,t*w-x*h+y*u+z*v,t*h+x*w-y*v+z*u)
def inv(a):return a[0],-a[1],-a[2],-a[3]
powers=[one,k,qmul(k,k),inv(k)]
def link(x,j):
 t,x1,_,_=x;t%=N
 if j==0:return i if t==N-1 else one
 if j==1:return i if x1%N==N-1 else one
 if j==2:return powers[x1%4]
 if j==3:return k if t in (1,12) else one
 return one
def path(x,seq):
 x=list(x);p=one
 for d,z in seq:
  if z<0:x[d]-=1
  q=link(x,d);p=qmul(p,q if z>0 else inv(q))
  if z>0:x[d]+=1
 return p
def clov(x):
 out={}
 for a in range(4):
  for b in range(a+1,4):
   ps=(( (a,1),(b,1),(a,-1),(b,-1)),((b,1),(a,-1),(b,-1),(a,1)),((a,-1),(b,-1),(a,1),(b,1)),((b,-1),(a,1),(b,1),(a,-1)))
   q=[path(x,p) for p in ps];assert all(not t[1] and not t[2] for t in q)
   c=F(sum(t[3] for t in q),2)
   if c:out[a,b]=c
 return out
def gt(x,y):
 return x^y,(-1)**sum(bool(x&(1<<i))*bool(y&(1<<j)) for i in range(4) for j in range(i))
def trace(*ops):
 p,s=0,4
 for q in ops:
  p,k=gt(p,q);s*=k
 return s if p==0 else 0
def deck(t,kind,x=1):
 out=[]
 for (a,b),v in clov((t,x,0,0)).items():
  z=(1<<a)|(1<<b)
  if kind=='c':out.append((z,v))
  elif (kind=='tau')==(a==0):
   w,s=gt(1,z);out.append((w,s*v))
 return out
for t in (0,11,12,13):print(t,[(x,clov((t,x,0,0))) for x in (0,1,34,35)])
import numpy as np
from math import factorial
from functools import lru_cache
def atan(x,n=40):
    z=sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n))
    e=x**(2*n+1)/F(2*n+1)
    return z,z+e if n%2==0 else z-e
lo5,hi5=atan(F(1,5)); lo239,hi239=atan(F(1,239))
pi0,pi1=16*lo5-4*hi239,16*hi5-4*lo239
assert pi0<pi1 and pi1-pi0<F(1,10**50)
old0,old1=pi0,pi1
T=10**30
pi0,pi1=F(int(old0*T),T),F(int(old1*T)+1,T)
assert pi0<old0<old1<pi1
@lru_cache(None)
def trig(a,odd):
    a=(F(a)+1)%2-1
    x=a*pi0
    n=40
    s=sum((-1)**k*x**(2*k+odd)/factorial(2*k+odd) for k in range(n))
    e=abs(x)**(2*n+odd)/factorial(2*n+odd)+abs(a)*(pi1-pi0)
    # Degree <=79 cosine/sine truncated Taylor point; alternating decreasing tail.
    y=float(s)
    assert abs(F.from_float(y)-s)+e<F(1,10**15)
    return y

def exp(p):
 return trig(p,0)+1j*trig(p,1)
pt=[F(2*j,N) for j in range(N)]; px=[F(2*j+1,N) for j in range(N)]
cp,sp=[np.array([trig(r,k) for r in pt])[:,None] for k in (0,1)]
cq,sq=[np.array([trig(r,k) for r in px])[None,:] for k in (0,1)]
v=np.array([[exp((x-1)*q) for q in px] for x in range(N)])
def evaln(der):
 A=2-cp-cq; den=A*A+sp**2+sq**2
 assert np.min(den)>1/144
 G=(A,-1j*sp,-1j*sq)
 if der:G=(1-2*A*A/den,2j*A*sp/den,2j*A*sq/den)
 def mark(t,k,i):
  u=np.array([exp(t*p) for p in pt])[:,None]/den
  Z=np.array([np.sum(u*b,axis=0) for b in G])
  X=(v@Z.T).real/N**2
  return -sum(trace(i,h,j,z)*float(a)*b*float(w) for x,g in enumerate(X) for h,a in deck(t,k,x) for j,b in zip((0,1,2),g) for z,w in deck(0,'c'))
 c1,c2=[mark(12,'c',p) for p in (0,1)]
 t1,t2=[(mark(13,'tau',p)-mark(11,'tau',p))/2 for p in (1,0)]
 r1,r2=[(mark(13,'r',p)-mark(11,'r',p))/2 for p in (1,0)]
 return c1,c2,t1,t2,r1,r2
e=F(1,20155392)
def iv(v,rad):return v-rad,v+rad
def mul(a,b):
 c=[x*y for x in a for y in b];return min(c),max(c)
def diff(a,b):return a[0]-b[1],a[1]-b[0]
# norm_G<12 on the entire interval. Use unweighted 36-coordinate absolute sum and spin-trace ≤4.
def L(t,k):
 return 4*sum(abs(z) for x in range(N) for _,z in deck(t,k,x))*sum(abs(z) for _,z in deck(0,'c'))
L0=L(12,'c'); L1=(L(13,'tau')+L(11,'tau'))/2; L2=(L(13,'r')+L(11,'r'))/2
assert max(L0,L1,L2)<=1000
b0=tuple(F.from_float(float(x)) for x in evaln(False)); b1=tuple(F.from_float(float(x)) for x in evaln(True))
for mlo,mhi in ((-e,e),(-e,-e),(e,e)):
 mc=(mlo+mhi)/2; mw=(mhi-mlo)/2
 mags=[iv(v+mc*d,F(1,10**8)+mw*abs(d)+ e*F(1,10**7)+e*e*12**3*l) for v,d,l in zip(b0,b1,(L0,L0,L1,L1,L2,L2))]
 c1,c2,t1,t2,r1,r2=mags
 P=diff(mul(t1,r2),mul(t2,r1))
 D=diff(mul(c1,t2),mul(c2,t1))
 assert P[0]>F(232,10**7) and D[0]>F(868,10**7)
 print('m interval',float(mlo),float(mhi),'P=',tuple(map(float,P)),'D=',tuple(map(float,D)))
print('midpoint native derivative',tuple(map(float,b1)),'L',L0,L1,L2)
