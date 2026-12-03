import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import ive
from numpy.polynomial.legendre import leggauss
from numpy.linalg import solve,det
from functools import lru_cache
N=36; beta=4*np.log(N)
sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
g0=np.diag([1,1,-1,-1]);g=[g0]+[np.block([[0*s,-1j*s],[1j*s,0*s]]) for s in sig];I=np.eye(4)
p=2*np.pi*np.arange(N)/N
p=np.array(np.meshgrid(p,p,p,indexing='ij')).reshape(3,-1)
cs=np.cos(p); sn=np.sin(p); a=3.5-cs.sum(0); S=(sn**2).sum(0); D=np.sqrt(((a-1)**2+S)*((a+1)**2+S)); rho=2*a/(a*a+1+S+D)
def T(t,rho=rho,D=D):
 t=abs(t)
 return (rho**t-rho**(N-t))/((1+rho**N)*D)
@lru_cache(None)
def prop(t,x,y,z,a=a,sn=sn):
 C=np.cos(x*p[0]+y*p[1]+z*p[2]);sin=np.sin(x*p[0]+y*p[1]+z*p[2]);tt=T(t)
 out=np.mean((a*tt-(T(t-1)+T(t+1))/2)*C)*I+np.mean((T(t-1)-T(t+1))*C/2)*g0
 for i in range(3):out=out+np.mean(sn[i]*sin*tt)*g[i+1]
 return np.kron(out,np.eye(3))
def G(L,R):
 return np.block([[prop(*(p-q for p,q in zip(x,y))) for y in R]for x in L])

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
def tables():
 k=np.arange(N); k=np.where(k>N//2,k-N,k)
 x=J(3.1415926535897927,3.141592653589794)*k/18
 y=x*x; t=J(np.ones(N));cs=t;sn=x;u=x
 for n in range(1,25):
  t=-t*y/((2*n-1)*(2*n));cs=cs+t
  u=-u*y/((2*n)*(2*n+1));sn=sn+u
 z=J(-1e-37,1e-37);return cs+z,sn+z
P=np.array(np.meshgrid(np.arange(N),np.arange(N),np.arange(N),indexing='ij')).reshape(3,-1); cs,sn=tables()
CI=[cs.ix(i) for i in P]; SI=[sn.ix(i) for i in P]
a=3.5-sum(CI);S=sum(t*t for t in SI);DN=(((a-1)*(a-1)+S)*((a+1)*(a+1)+S)).root()
rho=2*a/(a*a+1+S+DN);den=(1+rho**N)*DN
@lru_cache(None)
def TI(t):
 t=abs(t);return (rho**t-rho**(N-t))/den
@lru_cache(None)
def error(t,x,y,z):
 ph=(x*P[0]+y*P[1]+z*P[2])%N;C=cs.ix(ph);si=sn.ix(ph)
 tt=TI(t)
 z=[((a*tt-(TI(t-1)+TI(t+1))/2)*C).mean(),((TI(t-1)-TI(t+1))*C/2).mean()]+[(v*si*tt).mean() for v in SI]
 center=np.array([(v.a+v.b)*.5 for v in z]); ec=np.array([(v.b-v.a)*.5 for v in z])
 out=center[0]*I
 for k in range(4):out=out+center[k+1]*g[k]
 # each named basis matrix norm one.
 return out,float(np.sum(ec))+1e-15

def endpoints(t,i):
 return [(t,0,0,0),(t,*np.eye(3,dtype=int)[i-1])]
def msites(t,i):
 pts=[]
 for j in range(1,4):
  if i==j:continue
  for x in endpoints(t,i):
   for sign in [-1,1]:
    z=np.array(x);z[j]+=sign
    pts.append(tuple(z))
 return pts
A=endpoints(0,1);B=endpoints(12,2)+endpoints(11,1);s=msites(0,1)
def bound(L,R):
 blocks=[[error(*(p-q for p,q in zip(x,y))) for y in R] for x in L]
 mat=np.block([[e[0] for e in row] for row in blocks])
 err=np.linalg.norm(np.array([[e[1] for e in row] for row in blocks]),'fro')
 Orig=np.block([[prop(*(p-q for p,q in zip(x,y))).reshape(4,3,4,3)[:,0,:,0] for y in R] for x in L])
 diff=np.linalg.norm(Orig-mat,'fro')+1e-16
 return np.sqrt(np.linalg.norm(mat,1)*np.linalg.norm(mat,np.inf))+err,err+diff

for name,L,R in [('AA',A,A),('BB',B,B),('AB',A,B),('BA',B,A),('As',A,s),('Bs',B,s),('B12',B[:2],B[2:]),('B21',B[2:],B[:2])]:
 print(name,bound(L,R))
for h,typ,i in [(11,'E',2),(11,'B',1),(12,'E',1),(12,'B',2),(13,'E',2)]:
 r=endpoints(h,i) if typ=='E' else msites(h,i)
 print(typ,h,*(bound(r,H) for H in [A,B,s]),flush=True)

