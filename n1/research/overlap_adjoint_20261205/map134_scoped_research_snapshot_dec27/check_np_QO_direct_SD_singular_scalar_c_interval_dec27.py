
import numpy as np, math,itertools as it
from fractions import Fraction
PI=(np.nextafter(np.pi,-np.inf),np.nextafter(np.pi,np.inf))
def lo(x):return np.nextafter(x,-np.inf)
def hi(x):return np.nextafter(x,np.inf)
def ia(a,b):return lo(a[0]+b[0]),hi(a[1]+b[1])
def ing(a):return -a[1],-a[0]
def im(a,b):
 v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
 return lo(np.minimum.reduce(v)),hi(np.maximum.reduce(v))
def isq(a):
 mn=np.minimum(a[0]*a[0],a[1]*a[1]);mn=np.where((a[0]<=0)&(a[1]>=0),0,mn);mx=np.maximum(a[0]*a[0],a[1]*a[1]);return lo(mn),hi(mx)
def ii0(a):
 assert np.all(a[0]>0) or np.all(a[1]<0),('inv',np.min(a[0]),np.max(a[1]))
 return lo(1/a[1]),hi(1/a[0])
def idiv(a,b):return im(a,ii0(b))
def isqrt(a):
 assert np.all(a[0]>=0)
 return lo(np.sqrt(a[0])),hi(np.sqrt(a[1]))
def ci(v):
 x=float(v);return lo(x),hi(x)
IZ=(0.,0.);IO=(1.,1.)
def powi(a,n):
 if n<0:return powi(ii0(a),-n)
 r=IO
 while n:
  if n&1:r=im(r,a)
  n//=2
  if n:a=isq(a)
 return r
# Point sin,cos rigorous Taylor on [0,pi/2+small].
def trighalf(x):
 xx=(lo(x),hi(x));t=isq(xx);one=IO;ss=xx;cc=one;a=xx;b=one
 for j in range(1,18):
  a=ing(idiv(im(a,t),(float(2*j*(2*j+1)),float(2*j*(2*j+1)))))
  b=ing(idiv(im(b,t),(float((2*j-1)*(2*j)),float((2*j-1)*(2*j)))))
  ss=ia(ss,a);cc=ia(cc,b)
 # remainder ≤(pi/2+ulp)^36/36! <1e-31
 return ia(ss,(-1e-29,1e-29)),ia(cc,(-1e-29,1e-29))
def xinputs(kl,kh):
 sl,cl=trighalf(kl/2);su,cu=trighalf(kh/2)
 sh=(np.maximum(0,sl[0]),np.where(kh>=PI[0],1.,np.minimum(1,su[1])));ch=(np.maximum(0,cu[0]),np.minimum(1,cl[1]))
 x=im((4.,4.),isq(sh));x=(np.maximum(0,x[0]),np.minimum(4,x[1]))
 sn=im((2.,2.),im(sh,ch));sn=(np.maximum(0,sn[0]),np.minimum(1,sn[1]))
 co=ia(IO,ing(im((.5,.5),x)))
 return x,sn,co
# interval Taylor jets through arbitrary selected order J (global bounded fixed 4)
J=4
def jc(v):return [v]+[IZ]*J
def ja(a,b):return [ia(x,y)for x,y in zip(a,b)]
def jneg(a):return [ing(x)for x in a]
def jm(a,b):
 out=[]
 for n in range(J+1):
  q=IZ
  for i in range(n+1):
   if a[i] is IZ or b[n-i] is IZ:continue
   q=ia(q,im(a[i],b[n-i]))
  out.append(q)
 return out
def jscale(a,c):return [im(x,c)if x is not IZ else IZ for x in a]
def jinv(a):
 b=[ii0(a[0])]
 for n in range(1,J+1):
  t=IZ
  for i in range(1,n+1):
   if a[i] is IZ or b[n-i] is IZ:continue
   t=ia(t,im(a[i],b[n-i]))
  b.append(ing(im(b[0],t)))
 return b
def jsqrt(a):
 b=[isqrt(a[0])];den=im((2.,2.),b[0])
 for n in range(1,J+1):
  t=IZ
  for i in range(1,n):
   t=ia(t,im(b[i],b[n-i]))
  b.append(idiv(ia(a[n],ing(t)),den))
 return b
def jpow(a,n):
 if n<0:return jpow(jinv(a),-n)
 r=jc(IO);x=a
 while n:
  if n&1:r=jm(r,x)
  n//=2
  if n:x=jm(x,x)
 return r
def jsum(xs):
 r=jc(IZ)
 for x in xs:r=ja(r,x)
 return r
def jprod(xs):
 r=jc(IO)
 for x in xs:r=jm(r,x)
 return r
def gnodes(ii,N):
 root=isqrt((3.,3.));d=ii0(im((2.,2.),root));gp=ia((.5,.5),d);gm=ia((.5,.5),ing(d))
 for ss in it.product(range(2),repeat=4):
  l=[];u=[]
  for j,s in enumerate(ss):
   g=gp if s else gm;xx=im(PI,idiv(ia((ii[:,j].astype(float),ii[:,j].astype(float)),g),(float(N),float(N))))
   l.append(xx[0]);u.append(xx[1])
  yield np.stack(l,axis=1),np.stack(u,axis=1)

def cf(kl,kh,axis=None):
 X,S,C=xinputs(kl,kh);xs=[]
 for i in range(4):
  z=jc((X[0][:,i],X[1][:,i]))
  if axis==i and J>=1:
   sn=(S[0][:,i],S[1][:,i]);co=(C[0][:,i],C[1][:,i])
   z[1]=im((2.,2.),sn);z[2]=co;z[3]=im(ci(-1/3),sn);z[4]=im(ci(-1/12),co)
  xs.append(z)
 A=jsum(xs);E3=jsum([jprod([xs[i]for i in ss])for ss in it.combinations(range(4),3)])
 out=jm(E3,jpow(A,-4));out[0]=(np.maximum(0,out[0][0]),np.minimum(out[0][1],hi(1/(16*A[0][0]))))
 return out
def integ(N):
 global J
 inds=list(it.combinations_with_replacement(range(N),4));sl=0.;su=hi((PI[1]/N)**2/256);mid=0.
 h=hi(PI[1]/(2*N));fac=hi(hi(hi(h*h)*hi(h*h))*hi(4/45))
 for start in range(1,len(inds),2048): # omit origin cube exactly
  idx=np.array(inds[start:start+2048]);wts=np.array([math.factorial(4)//math.prod(math.factorial(e.count(x))for x in set(e))for e in inds[start:start+2048]],float)
  kl=np.maximum(0,lo(PI[0]*lo(idx.astype(float)/N)));kh=hi(PI[1]*hi((idx+1).astype(float)/N))
  J=0;direct=cf(kl,kh)[0];q=IZ
  for l,u in gnodes(idx,N):q=ia(q,im((1/16,1/16),cf(l,u)[0]))
  J=4;ds=np.zeros(len(idx))
  for ax in range(4):
   z=cf(kl,kh,axis=ax)[4];ds=hi(ds+np.maximum(abs(z[0]),abs(z[1])))
  err=hi(fac*ds);low=np.maximum(direct[0],lo(q[0]-err));up=np.minimum(direct[1],hi(q[1]+err))
  assert np.all(low<=up)
  l,u=im((low,up),(lo(wts/N**4),hi(wts/N**4)))
  for x in l:sl=lo(sl+x)
  for x in u:su=hi(su+x)
  mid+=float(np.sum(wts*(q[0]+q[1])/2/N**4))
 print('IC',N,sl,su,mid,flush=True)
 return sl,su
for N in [16,32]:
 l,u=integ(N)
 Z=(.1549329853774398,.15493438149590594);Q=ia(im(ci(Fraction(1,48)),Z),idiv(ci(Fraction(1,192)),isq(PI)));Q=ia(Q,ing(im(ci(Fraction(3,5)),(l,u))))
 print('I_S',N,Q,flush=True)
