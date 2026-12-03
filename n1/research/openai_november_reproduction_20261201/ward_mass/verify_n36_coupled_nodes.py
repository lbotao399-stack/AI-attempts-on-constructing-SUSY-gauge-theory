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
met=np.zeros(4);normlo=0.;drophi=0.
for i,(t,w) in enumerate(zip(tt,wbase*np.exp(5*beta*(tt-1)))):
 cs=Ics.ix(i);sn=Isn.ix(i)
 qi=J(1)-cs
 wn=2856 # placeholder never used
 q=np.array([t,0.,0.,np.sqrt(1-t*t)])
 Ir=(cs+5)* (cs+5)+sn*sn
 Irr=Ir.root()
 vc=np.array([5+t,0.,0.,q[3]]);vn=np.linalg.norm(vc);v=vc/vn
 s0=(cs+5)/Irr;s3=sn/Irr
 sw=w*wbase*np.exp(beta*(vn*tt-6))
 swi=Iw.ix(i)*Iw*expneg(5*Ibeta*qi+Ibeta*(6-Irr*Ics))
 err=np.maximum(abs(swi.a-sw),abs(swi.b-sw))
 met[0]=max(met[0],np.max(err/swi.a))
 normlo+=swi.a.sum()
 drophi+=swi.b[sw<1e-25].sum()
 met[1]=max(met[1],abs(sn.a-q[3]),abs(sn.b-q[3]),abs(cs.a-q[0]),abs(cs.b-q[0]))
 om=np.array([-v[3],0,0,v[0]])
 for l,vw,il,ivw in zip(gl,gw/2,Igl,Igw):
  QQ=tt[:,None]*v+np.sqrt(1-tt[:,None]**2)*(l*om+np.sqrt(1-l*l)*np.array([0.,1.,0.,0.]))
  S=[Ics*s0-Isn*il*s3,Isn*(1-il*il).root(),J(0),Ics*s3+Isn*il*s0]
  for k,K in enumerate(S):
   met[2]=max(met[2],np.max(np.maximum(abs(K.a-QQ[:,k]),abs(K.b-QQ[:,k]))))
  met[3]=max(met[3],abs(ivw.a-vw)/vw,abs(ivw.b-vw)/vw)
print('max relative weights; q2 and q3 component max errors; GL relative:',met)
print('normlo,abs omitted frac upper',normlo,drophi/normlo)

