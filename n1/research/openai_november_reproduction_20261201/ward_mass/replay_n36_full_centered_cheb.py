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

def qmult(q,w):
 return np.r_[q[0]*w[0]-q[1:]@w[1:],q[0]*w[1:]+w[0]*q[1:]+np.cross(q[1:],w[1:])]
def inv(q):return q*np.array([1,-1,-1,-1])
def xs(h):
 return endpoints(h)+[(h,x,y,0)for x in range(2)for y in [-1,1]]+[(h,x,0,z)for x in range(2)for z in [-1,1]]
def mag(q):
 cols=[np.zeros((4,12))]*2
 for gam in [g[1]@g[2],g[1]@g[3]]:
  for _ in range(2):
   for sig in [-1,1]:
    cols.append(np.kron(gam,(sig*q[1:]/4).reshape(1,3)))
 return np.hstack(cols)
def ele(qm,q,qp):
 L=qmult(q,inv(qm))+qmult(qp,inv(q))
 R=qmult(inv(qm),q)+qmult(inv(q),qp)
 return np.hstack([np.kron(g[0]@g[1],(z[1:]/4).reshape(1,3)) for z in [L,R]]+[np.zeros((4,96))])
A=endpoints(0);B=endpoints(12)+endpoints(13);s=xs(0);r=sum([xs(h)for h in [11,12,13]],[])
GAA=G(A,A);GBB=G(B,B);GAB=G(A,B);GBA=G(B,A);GAs=G(A,s);GBs=G(B,s);GrA=G(r,A);GrB=G(r,B);Grs=G(r,s)
qflat=np.array([1,0,0,0])
def spins(M):
 d=np.diag(M).real/36**3
 return np.array([sum(d[:2]),-sum(d[2:])])
def make_sinks(q,Q):
 return [(mag(qflat),ele(qflat,qflat,q)),(mag(q),ele(qflat,q,Q)),(mag(Q),ele(q,Q,qflat))]
def responses(B,E):
 c=B[1]+E[1]; Dt=(B[2]+E[2]-B[0]-E[0])/2; tau=(E[2]-E[0])/2
 return np.array([c[0]-c[1],c[0]+c[1],sum(tau),tau[0]-tau[1],sum(Dt)-2*sum(tau),Dt[0]-Dt[1]-2*(tau[0]-tau[1])])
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
b=6*beta
d=np.trace(prop(0,1,0,0).reshape(4,3,4,3)[:,0,:,0]@(I-g[1]))/4
mom=3/b*ive(3,b)/ive(1,b)+4*d*(1+d)*15/b**2*ive(4,b)/ive(1,b)
rho0=.25;t0=np.sqrt(1-rho0*rho0);lam=t0*rho0*rho0*(1+4*d*(1+d)*rho0**2)
al=[]
for n in np.r_[np.eye(3),-np.eye(3)]:
 w=np.r_[t0,rho0*n];Y,P=dress(DD(w),GAA);pin=mag(w).conj().T
 al.append((Y,P*mom.real/lam.real/6,GAs@pin,GBs@pin,Grs@pin))
r2=3/b*ive(2,b)/ive(1,b);r4=15/b**2*ive(3,b)/ive(1,b)
c0=4*d.real*(1+d.real)
vac0=1+2*c0*r2+c0**2*r4
def row(q,Q):
 V=np.zeros((48,48),complex);V[:24,:24]=DD(q);V[24:,24:]=DD(Q)
 X,P=dress(V,GBB)
 sinks=make_sinks(q,Q)
 def apply(f):
  return np.concatenate([sed@f[120*j:120*(j+1)] for j,BEs in enumerate(sinks) for sed in BEs])
 grA=apply(GrA);grB=apply(GrB)@X;v=grA-grB@GBA
 F=np.zeros((24,4),complex)
 for Y,P0,as0,bs0,rs0 in al:
  u=bs0-GBA@Y@as0
  M1=apply(rs0)-grA@Y@as0-grB@u
  out3=v@Y@GAB@X@u-.5*np.einsum('ij,ji->',X@GBA@Y,GAB)*M1
  F+=P*P0*out3
 BE=np.array([spins(block)for block in F.reshape(6,4,4)]).reshape(3,2,2)
 return np.r_[responses(BE[:,0,:],BE[:,1,:]),P*vac0,BE[:,0,:].ravel(),BE[:,1,:].ravel()]
def explicit(nn,cut):
 th=np.pi*np.arange(1,nn+1)/(nn+1);tt=np.cos(th);wbase=2/(nn+1)*np.sin(th)**2
 gl,gw=leggauss(5);out=np.zeros(19);norm=0;drop=0;n=0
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

