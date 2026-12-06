import numpy as np
from scipy.special import roots_legendre
import mpmath as mp
from fractions import Fraction as F
import math
mp.mp.dps=65
S=10**100; T=10**35; DLT=10**5
def leg_mp(x,n):
 p,q=mp.mpf(1),x
 for k in range(1,n): p,q=q,((2*k+1)*x*q-k*p)/(k+1)
 return p,q
def leg_exact(x,n):
 l0=h0=S; l=h=x*(S//T)
 for k in range(1,n):
  u=x*(l if x>=0 else h); v=x*(h if x>=0 else l)
  lo=(2*k+1)*u-k*T*h0; hi=(2*k+1)*v-k*T*l0
  den=T*(k+1)
  l0,h0,l,h=l,h,lo//den,-((-hi)//den)
 return (F(l0,S),F(h0,S)),(F(l,S),F(h,S))
def sqf(v):
 a,b=v;return (F(0) if a<=0<=b else min(a*a,b*b),max(a*a,b*b))
def pfmul(a,b):
 z=[x*y for x in a for y in b];return min(z),max(z)
def pfadd(a,b):return a[0]+b[0],a[1]+b[1]
def pfneg(a):return -a[1],-a[0]
def pfinv(a):
 assert a[0]>0
 return 1/a[1],1/a[0]
def gauss(n):
 seed,_=roots_legendre(n); nodes=[];weights=[];prev=-T
 for x0 in seed:
  x=mp.mpf(float(x0))
  for k in range(5):
   p,q=leg_mp(x,n);d=n*(p-x*q)/(1-x*x);x-=q/d
  k=int(mp.nint(x*T));lo=k-DLT;hi=k+DLT
  assert -T<lo<=hi<T and prev<lo
  prev=hi
  pl=leg_exact(lo,n)[1];ph=leg_exact(hi,n)[1]
  assert pl[1]<0<ph[0] or ph[1]<0<pl[0]
  p,q=leg_exact(k,n); xx=F(k,T)
  deriv=pfmul((F(n)/(1-xx*xx),)*2,pfadd(p,pfneg(pfmul((xx,xx),q))))
  er=F(n**4*DLT,T); deriv=(deriv[0]-er,deriv[1]+er)
  root=(F(lo,T),F(hi,T))
  denom=pfmul(pfadd((F(1),F(1)),pfneg(sqf(root))),sqf(deriv))
  weight=pfinv(denom)
  nodes.append(root);weights.append(weight)
 return nodes,weights
def atan_bounds(k,n=50):
 s=sum((F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(n)),F(0))
 r=F(1,(2*n+1)*k**(2*n+1))
 return (s,s+r) if n%2==0 else (s-r,s)
pi=pfadd(pfmul((F(16),)*2,atan_bounds(5)),pfmul((F(-4),)*2,atan_bounds(239)))
assert F(31415,10000)<pi[0]<pi[1]<F(22,7)
down=lambda x:np.nextafter(x,-np.inf)
up=lambda x:np.nextafter(x,np.inf)
def fi(x):
 l,h=down(float(x)),up(float(x))
 assert F.from_float(float(l))<=x<=F.from_float(float(h))
 return l,h
def cv(a):
 l,h=down(float(a[0])),up(float(a[1]))
 assert F.from_float(float(l))<=a[0]<=a[1]<=F.from_float(float(h))
 return l,h
def add(a,b):return down(a[0]+b[0]),up(a[1]+b[1])
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 x=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
 return down(np.minimum(np.minimum(x[0],x[1]),np.minimum(x[2],x[3]))),up(np.maximum(np.maximum(x[0],x[1]),np.maximum(x[2],x[3])))
def sq(a):
 lo,hi=a;x=lo*lo;y=hi*hi
 return np.where((lo<=0)&(hi>=0),0.,down(np.minimum(x,y))),up(np.maximum(x,y))
def inv(a):
 assert np.min(a[0])>0
 return down(1/a[1]),up(1/a[0])
def div(a,b):return mul(a,inv(b))
def rt(a):
 assert np.min(a[0])>0
 l=down(np.sqrt(a[0]));h=up(np.sqrt(a[1]))
 for k in range(3):
  l=np.where(up(l*l)>a[0],down(l),l);h=np.where(down(h*h)<a[1],up(h),h)
 assert np.all(up(l*l)<=a[0]) and np.all(down(h*h)>=a[1])
 return l,h
C=lambda x:(float(x),float(x))
def scale(a,k):return mul(a,C(k))
def reshape(a,s):return a[0].reshape(s),a[1].reshape(s)
def composite(n,m,scale_iv):
 n0,w0=gauss(n); nodes=[];weights=[]
 for j in range(m):
  for x,w in zip(n0,w0):
   y=pfmul((F(1,2*m),)*2,pfadd(x,(F(2*j+1),)*2))
   nodes.append(cv(pfmul(y,scale_iv)));weights.append(cv(pfmul(w,(F(1,m),)*2)))
 return (np.array([x[0] for x in nodes]),np.array([x[1] for x in nodes])),(np.array([x[0] for x in weights]),np.array([x[1] for x in weights]))
print('root validation start',flush=True)
r,wr=composite(96,4,pi); t,wt=composite(64,2,(F(1),F(1)))
print('root validation passed',len(r[0]),len(t[0]),flush=True)
assert np.finfo(np.float64).nmant==52
assert F(22,7)**38/F(math.factorial(38))<F(1,10**20)
def trigpoly(p,sinc):
 z=sq(p);n=18
 coef=lambda j:F((-1)**j,math.factorial(2*j+(1 if sinc else 0)))
 a=fi(coef(n))
 for j in range(n-1,-1,-1):a=add(mul(a,z),fi(coef(j)))
 return add(a,cv((-F(1,10**20),F(1,10**20))))
def trig(p):
 c=trigpoly(p,False);s=mul(p,trigpoly(p,True));co=[C(1),c];si=[C(0),s]
 for k in range(2,5):
  co.append(sub(mul(co[-1],c),mul(si[-1],s)));si.append(add(mul(si[-1],c),mul(co[-2],s)))
 return co,[mul(s,v) for v in si]
P=[(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,0)]; ww=[-24,419,-32,-1574,221,-10,1000]
HH=sorted(set(tuple(sorted((abs(x[1]-y[0]),abs(x[0]-y[1])))) for x in P for y in P))
out=np.zeros((len(HH),3))
W=wt[0][:,None]*wt[0][None,:]
assert np.min(wr[0])>0 and np.min(wt[0])>0
assert np.sum(up(wr[1]-wr[0]))+2*np.sum(up(wt[1]-wt[0]))<1e-12
# Exact independent sum of binary endpoints confirms weight width budget.
assert sum((F.from_float(float(b))-F.from_float(float(a)) for a,b in zip(*wr)),F(0))+2*sum((F.from_float(float(b))-F.from_float(float(a)) for a,b in zip(*wt)),F(0))<F(1,10**12)
kw=tw=0.
for ix in range(len(r[0])):
 R=(r[0][ix],r[1][ix]);p0=R;p1=mul(R,reshape(t,(-1,1)));p2=mul(R,reshape(t,(1,-1)))
 v1=reshape(t,(-1,1));v2=reshape(t,(1,-1))
 a0=scale(sq(trigpoly(scale(p0,.5),True)),.5)
 a1=scale(mul(sq(v1),sq(trigpoly(scale(p1,.5),True))),.5)
 a2=scale(mul(sq(v2),sq(trigpoly(scale(p2,.5),True))),.5)
 A=add(add(a0,a1),a2);B=add(add(mul(a0,a1),mul(a0,a2)),mul(a1,a2));R2=sq(R)
 J=add(A,mul(R2,B));K=add(C(2),mul(R2,add(scale(A,3),mul(R2,B))))
 root=rt(mul(J,K));D=add(C(1),mul(R2,A))
 I0=div(R,scale(root,2))
 IW=add(div(R2,scale(D,2)),div(mul(mul(sq(R2),R),sub(sq(A),B)),scale(mul(D,root),2)))
 kw=max(kw,float(np.max(up(I0[1]-I0[0]))),float(np.max(up(IW[1]-IW[0]))))
 assert np.max(np.abs(I0[0]))<4 and np.max(np.abs(IW[0]))<6
 c0,s0=trig(p0);c1,s1=trig(p1);c2,s2=trig(p2)
 for cs,ss in [(c0,s0),(c1,s1),(c2,s2)]:
  for a in cs+ss:tw=max(tw,float(np.max(up(a[1]-a[0]))))
 for c,s,d,u in [(c0,s0,c1,s1),(c1,s1,c0,s0),(c1,s1,c2,s2)]:
  for k,(i,j) in enumerate(HH):
   out[k,0]+=wr[0][ix]*np.sum(W*IW[0]*c[i][0]*d[j][0])
   out[k,1]+=wr[0][ix]*np.sum(W*I0[0]*s[i][0]*d[j][0])
   out[k,2]+=wr[0][ix]*np.sum(W*I0[0]*c[i][0]*u[j][0])
print('interval widths',kw,tw,flush=True)
assert kw<1e-9 and tw<1e-10
p0=float((pi[0]+pi[1])/2)
assert max(abs(F.from_float(p0)-x) for x in pi)<F(1,10**15)
out/=p0*p0
M=10**6
er=4*M*F(4,5)**192/F(1,5);et=4*M*F(5,7)**128/F(2,7)
assert er+2*et<F(11,10**12)
scale0=10**12
rounded=[[round(F.from_float(float(x))*scale0) for x in row] for row in out]
E=10**4
def intsq(v):
 l=int(v)-E; h=int(v)+E
 return (0 if l<=0<=h else min(l*l,h*h),max(l*l,h*h))
D={}
for h,row in zip(HH,rounded):
 a,b,c=map(intsq,row)
 D[h]=(2*(b[0]+c[0]-a[1]),2*(b[1]+c[1]-a[0]))
lo=hi=0
for i,x in enumerate(P):
 for j,y in enumerate(P):
  h=tuple(sorted((abs(x[1]-y[0]),abs(x[0]-y[1]))))
  l,u=D[h];w=ww[i]*ww[j]
  lo+=min(w*l,w*u);hi+=max(w*l,w*u)
print('centers',HH,rounded,flush=True)
print('Q interval',lo,hi,'scale',scale0**2,flush=True)
assert hi<-(scale0**2)//1000
