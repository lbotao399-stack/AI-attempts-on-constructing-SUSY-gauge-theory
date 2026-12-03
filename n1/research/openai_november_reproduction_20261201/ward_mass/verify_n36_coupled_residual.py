import numpy as np
from scipy.linalg import eigh_tridiagonal, lu_factor, lu_solve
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
def T(t):
 t=abs(t)
 return (rho**t-rho**(N-t))/((1+rho**N)*D)
@lru_cache(None)
def prop(t,x,y,z):
 C=np.cos(x*p[0]+y*p[1]+z*p[2]);sin=np.sin(x*p[0]+y*p[1]+z*p[2]);tt=T(t)
 out=np.mean((a*tt-(T(t-1)+T(t+1))/2)*C)*I+np.mean((T(t-1)-T(t+1))*C/2)*g0
 for i in range(3):out=out+np.mean(sn[i]*sin*tt)*g[i+1]
 return np.kron(out,np.eye(3))
def G(L,R):
 return np.block([[prop(*(p-q for p,q in zip(x,y))) for y in R]for x in L])
def skew(u):
 x,y,z=u;return np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
def DD(q):
 t=q[0];J=skew(q[1:]);R=2*J@J+2*t*J
 return np.block([[np.zeros((12,12)),-np.kron((I-g[1])/2,R)],[-np.kron((I+g[1])/2,R.T),np.zeros((12,12))]])
def endpoints(t):return [(t,0,0,0),(t,1,0,0)]
A=endpoints(0);B=endpoints(12)+endpoints(13);s=[(0,0,1,0)];r=[(12,0,1,0)]
GAA=G(A,A);GBB=G(B,B);GAB=G(A,B);GBA=G(B,A);GAs=G(A,s);GBs=G(B,s);GrA=G(r,A);GrB=G(r,B);Grs=G(r,s)
d=np.trace(prop(0,1,0,0).reshape(4,3,4,3)[:,0,:,0]@(I-g[1]))/4
print('d',d,flush=True)
mr=[0.,0.,0.,0.,0.,0.]; mn=1.
fn=lambda M:(1+2e-12)*np.linalg.norm(M,'fro')+1e-290
def dress(V,G):
 global mn
 D=np.eye(len(V))+V@G
 LUP,idx=lu_factor(D);X=lu_solve((LUP,idx),V);N=len(D); perm=np.arange(N);swap=0
 for i,j in enumerate(idx):
  if i!=j:perm[i],perm[j]=perm[j],perm[i];swap+=1
 L=np.tril(LUP,-1)+np.eye(N);U=np.triu(LUP);p=(-1)**swap*np.prod(np.diag(U))
 mr[0]=max(mr[0],np.linalg.norm(D@X-V,'fro'))
 mr[1]=max(mr[1],np.linalg.norm(L@U-D[perm],'fro'))
 mr[2]=max(mr[2],abs(p.imag))
 rnd=1e-13
 rsl=fn(D@X-V)+rnd*(fn(D)*fn(X)+fn(D@X)+fn(V))+1e-290
 rlu=fn(L@U-D[perm])+rnd*(fn(L)*fn(U)+fn(L@U)+fn(D))+1e-290
 rds=rnd*(fn(V)*fn(G)+fn(V@G)+np.sqrt(N))+1e-290
 mr[3]=max(mr[3],rsl);mr[4]=max(mr[4],rlu);mr[5]=max(mr[5],rds)
 mn=min(mn,p.real)
 assert rsl<1.0e-11 and rlu<1.0e-11 and rds<1.0e-11 and p.real>.4
 return X,np.sqrt(p.real)
al=[]
b=6*beta
mom=3/b*ive(3,b)/ive(1,b)+4*d*(1+d)*15/b**2*ive(4,b)/ive(1,b)
rho0=.25;t0=np.sqrt(1-rho0*rho0); lam=t0*rho0*rho0*(1+4*d*(1+d)*rho0**2)
for n in np.r_[np.eye(3),-np.eye(3)]:
 X,P=dress(DD(np.r_[t0,rho0*n]),GAA)
 # retain spin; contract source color on right
 Pin=np.kron(I,(rho0*n/4).reshape(3,1))
 al.append((X,P*mom.real/lam.real/6,Pin))
def row(q,Q):
 V=np.zeros((48,48),complex);V[:24,:24]=DD(q);V[24:,24:]=DD(Q)
 X,P=dress(V,GBB)
 pin=np.kron(I,(q[1:]/4).reshape(3,1))
 v=pin.T@(GrA-GrB@X@GBA)
 grX=pin.T@GrB@X
 m0=pin.T@Grs
 ret=np.zeros(2)
 for Y,P0,src in al:
  u=(GBs-GBA@Y@GAs)@src
  m1=(m0-pin.T@GrA@Y@GAs)@src-grX@u
  F3=v@Y@GAB@X@u-.5*np.einsum('ij,ji->',X@GBA@Y,GAB)*m1
  out=P*P0*np.diag(F3).real
  ret+=np.array([sum(out[:2]),sum(out[2:])])
 return ret
def gauss(b,n,M=512):
 j=np.arange(1,M+1); th=np.pi*j/(M+1); t=np.cos(th)
 w=np.sin(th)**2*np.exp(b*(t-1)); q=np.sqrt(w/w.sum())
 bas=[];aa=[];bb=[];pold=np.zeros_like(q); bv=0
 for k in range(n):
  bas.append(q);v=t*q-bv*pold; av=q@v;v=v-av*q
  for _ in range(2):
   for s in bas:v-=s*(s@v)
  ba=np.linalg.norm(v);aa.append(av);bb.append(ba);pold,q,bv=q,v/ba,ba
 u,V=eigh_tridiagonal(aa,bb[:-1]);return u,V[0]**2
def run(n,M):
 xt,wt=gauss(5*beta,n,M);gl,gw=leggauss(5);out=np.zeros(2);norm=0
 for t,w in zip(xt,wt):
  q=np.r_[t,0.,0.,np.sqrt(1-t*t)]
  vc=np.array([5+t,0.,0.,q[3]]); vn=np.linalg.norm(vc); v=vc/vn; orth=np.array([-v[3],0,0,v[0]])
  st,sw=gauss(beta*vn,5,M); w=w*2*ive(1,beta*vn)*np.exp(beta*(vn-6))/(beta*vn)
  norm+=w
  for s,u in zip(st,sw):
   for l,vw in zip(gl,gw/2):
    Q=s*v+np.sqrt(1-s*s)*(l*orth+np.sqrt(1-l*l)*np.array([0.,1.,0.,0.]))
    out+=row(q,Q)*w*u*vw
 print('rule',n,M,out/norm,flush=True)

def explicit(nn,cut):
 th=np.pi*np.arange(1,nn+1)/(nn+1);tt=np.cos(th);wbase=2/(nn+1)*np.sin(th)**2
 gl,gw=leggauss(5);out=np.zeros(2);norm=0;drop=0;n=0
 for t,w in zip(tt,wbase*np.exp(5*beta*(tt-1))):
  q=np.r_[t,0.,0.,np.sqrt(1-t*t)]
  vc=np.array([5+t,0.,0.,q[3]]);vn=np.linalg.norm(vc);v=vc/vn;orth=np.array([-v[3],0,0,v[0]])
  sw=w*wbase*np.exp(beta*(vn*tt-6))
  norm+=sw.sum()
  for s,u in zip(tt,sw):
   if u<cut:drop+=u;continue
   n+=1
   for l,vw in zip(gl,gw/2):
    Q=s*v+np.sqrt(1-s*s)*(l*orth+np.sqrt(1-l*l)*np.array([0.,1.,0.,0.]))
    out+=row(q,Q)*u*vw
 print('explicit',nn,'nodes',5*n,'omitted positive mass fraction',drop/norm,
       'norm',norm,'mean',*[f'{x:.16e}' for x in out/norm],flush=True)
explicit(250,1e-25)

print('max residuals',mr,'min det approx',mn,flush=True)

