import numpy as np
from numpy.polynomial.legendre import leggauss
# Directed endpoints via one-ulp nextafter on each elementary operation.
class J:
 def __init__(self,a,b=None):
  self.a=np.asarray(a,dtype=float);self.b=self.a if b is None else np.asarray(b,dtype=float)
 def __add__(u,v):
  v=v if isinstance(v,J) else J(v)
  return J(np.nextafter(u.a+v.a,-np.inf),np.nextafter(u.b+v.b,np.inf))
 __radd__=__add__
 def __neg__(u):return J(-u.b,-u.a)
 def __sub__(u,v):return u+-v
 def __rsub__(u,v):return -u+v
 def __mul__(u,v):
  v=v if isinstance(v,J) else J(v)
  t=np.broadcast_arrays(u.a*v.a,u.a*v.b,u.b*v.a,u.b*v.b)
  return J(np.nextafter(np.minimum.reduce(t),-np.inf),np.nextafter(np.maximum.reduce(t),np.inf))
 __rmul__=__mul__
 def __truediv__(u,v):
  v=v if isinstance(v,J) else J(v)
  assert np.all(v.a>0)
  return u*J(np.nextafter(1/v.b,-np.inf),np.nextafter(1/v.a,np.inf))
 def root(u):
  return J(np.nextafter(np.sqrt(np.maximum(u.a,0)),-np.inf),np.nextafter(np.sqrt(u.b),np.inf))
 def __pow__(u,n):
  if n==0:return J(1)
  if n==1:return u
  k=u**(n//2); z=k*k
  return z*u if n%2 else z
 def ix(u,r):return J(u.a[r],u.b[r])
 def mean(u):
  a=u.a.ravel();b=u.b.ravel();n=len(a)
  # np.sum pairwise actually stronger; use safe serial bound 2n u times norm one.
  A=float(np.sum(a));B=float(np.sum(b))
  err=np.nextafter(8*n*2**-52*np.sum(np.maximum(np.abs(a),np.abs(b))),np.inf)
  return J(np.nextafter((A-err)/n,-np.inf),np.nextafter((B+err)/n,np.inf))

def trig(x):
 y=x*x; t=J(np.ones_like(x.a));cs=t;sn=x;u=x
 for n in range(1,25):
  t=-t*y/((2*n-1)*(2*n));cs=cs+t
  u=-u*y/((2*n)*(2*n+1));sn=sn+u
 z=J(-1e-37,1e-37);return cs+z,sn+z
def expneg(s):
 s=J(np.maximum(s.a,0),np.maximum(s.b,0))/512
 assert np.all(s.b<1)
 t=J(np.ones_like(s.a));v=t
 for k in range(1,16):t=-t*s/k;v=v+t
 hi=v+t*(-s)/16
 return J(v.a,hi.b)**512
nn=250
pi=J(3.1415926535897927,3.141592653589794)
Ics,Isn=trig(pi*np.arange(1,nn+1)/(nn+1))
Iw=2*Isn*Isn/(nn+1)
Ibeta=J(14.33407575382442,14.33407575382446)
beta=4*np.log(36)
th=np.pi*np.arange(1,nn+1)/(nn+1);tt=np.cos(th);wbase=2/(nn+1)*np.sin(th)**2
gl,gw=leggauss(5)
Iv0=(J(5)-2*(J(10)/7).root()).root()/3;Iv1=(J(5)+2*(J(10)/7).root()).root()/3
Igl=[-Iv1,-Iv0,J(0),Iv0,Iv1]
Igwhi=(J(322)+13*J(70).root())/1800;Igwlo=(J(322)-13*J(70).root())/1800
Igw=[Igwlo,Igwhi,J(64)/225,Igwhi,Igwlo]

ws=wbase*np.exp(6*beta*(tt-1));ws/=ws.sum()
ww=Iw*expneg(6*Ibeta*(1-Ics));wnlo=float(np.sum(ww.a))*(1-1e-12);wnhi=float(np.sum(ww.b))*(1+1e-12);wsi=ww/J(wnlo,wnhi)
print('radial weight relative error',np.max(np.maximum(abs(wsi.a-ws),abs(wsi.b-ws))/wsi.a))
sample=ws[:,None]*ws[None,:]
tail=wsi.b[:,None]*wsi.b[None,:]
print('pair omitted upper',np.sum(tail[sample<1e-19])*(1+1e-12))
print('q2 max errors',np.max(np.maximum(abs(Ics.a-tt),abs(Ics.b-tt))),np.max(np.maximum(abs(Isn.a-np.sqrt(1-tt*tt)),abs(Isn.b-np.sqrt(1-tt*tt)))))
for l,vw,il,ivw in zip(gl,gw/2,Igl,Igw):
 exact=[Ics,Isn*(1-il*il).root(),J(0),Isn*il]
 obs=[tt,np.sqrt(1-tt*tt)*np.sqrt(1-l*l),np.zeros_like(tt),np.sqrt(1-tt*tt)*l]
 print('latitude',l,max(np.max(np.maximum(abs(K.a-v),abs(K.b-v)))for K,v in zip(exact,obs)),max(abs(ivw.a-vw),abs(ivw.b-vw))/vw)

