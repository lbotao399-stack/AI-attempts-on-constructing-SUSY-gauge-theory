import numpy as np
from scipy.linalg import eigh_tridiagonal,lu_factor,lu_solve, lu_factor, lu_solve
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

from scipy.linalg import eigh_tridiagonal
def DD(q,i):
 t=q[0];J=skew(q[1:]);R=2*J@J+2*t*J
 return np.block([[np.zeros((12,12)),-np.kron((I-g[i])/2,R)],[-np.kron((I+g[i])/2,R.T),np.zeros((12,12))]])
def endpoints(t,S=(0,0,0),i=1):
 return [(t,*S),(t,*(np.asarray(S)+np.eye(3,dtype=int)[i-1]))]
def gp(t,S,i):
 Bs=[];Es=[]
 for j in range(1,4):
  if j==i:continue
  for x in endpoints(t,S,i):
   for sign in [-1,1]:
    z=np.array(x);z[j]+=sign
    Bs.append((tuple(z),g[i]@g[j],sign))
 for x in endpoints(t,S,i):Es.append((x,g[0]@g[i]))
 return Bs,Es
def sumgam(pins,q,factor=1):
 return np.hstack([np.kron(p[1],(factor*p[2]*q[1:]/4).reshape(1,3)) for p in pins])
def sumE(pins,q,factor=1):
 return np.hstack([np.kron(p[1],(factor*q[1:]/4).reshape(1,3)) for p in pins])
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
A=endpoints(0);sb,_=gp(0,(0,0,0),1);s=[p[0] for p in sb];GAA=G(A,A);GAs=G(A,s)
b=6*beta
d=np.trace(prop(0,1,0,0).reshape(4,3,4,3)[:,0,:,0]@(I-g[1]))/4
mom=3/b*ive(3,b)/ive(1,b)+4*d*(1+d)*15/b**2*ive(4,b)/ive(1,b)
rt=.25;t0=np.sqrt(1-rt*rt);lam=t0*rt*rt*(1+4*d*(1+d)*rt**2)
source=[]
for n in np.r_[np.eye(3),-np.eye(3)]:
 q=np.r_[t0,rt*n];Y,P=dress(DD(q,1),GAA);pin=sumgam(sb,q).conj().T
 source.append((Y,P*mom.real/lam.real/6,pin,GAs@pin))
def spins(M):
 d=np.diag(M).real/36**3
 return np.array([sum(d[:2]),-sum(d[2:])])
def responses(B,E):
 c=B[1]+E[1]; Dt=(B[2]+E[2]-B[0]-E[0])/2; tau=(E[2]-E[0])/2
 return np.array([c[0]-c[1],c[0]+c[1],sum(tau),tau[0]-tau[1],sum(Dt)-2*sum(tau),Dt[0]-Dt[1]-2*(tau[0]-tau[1])])
nn=250;theta=np.pi*np.arange(1,nn+1)/(nn+1);ts=np.cos(theta);ws=2/(nn+1)*np.sin(theta)**2*np.exp(b*(ts-1));ws/=ws.sum();lats,lws=leggauss(5)
def calc(T,S,di,C=(0,0,0),ci=1):
 # Assumes there is no shared plaquette (at T!=12 and either S nonzero or di!=1).
 B=endpoints(12,C,ci)+endpoints(T,S,di)
 GBB=G(B,B);GAB=G(A,B);GBA=G(B,A);GBs=G(B,s)
 pinset=[]
 for h in [11,12,13]:
  sp=[];gp0=gp(h,C,ci);gp1=gp(h,S,di)
  for ty in [0,1]:
   for j,(tt,gg)in enumerate(zip([12,T],[gp0,gp1])):
    if ty==0 and tt==h:sp.append((j,0,1,gg[0]))
    if ty==1 and abs(tt-h)==1:sp.append((j,1,tt-h,gg[1]))
  pinset.append(sp)
 obs={}
 for j,sp in enumerate(pinset):
  for k,(rd,typ,sgn,ss) in enumerate(sp):
   r=[p[0]for p in ss]
   obs[j,k]=(G(r,A),G(r,B),[G(r,s)@x[2] for x in source])
 src=[(Y,P,as0,GBs@sp)for Y,P,sp,as0 in source]
 vals=np.zeros((2,3,2)); omitted=0.; num=0; vac=0.
 for t,wt in zip(ts,ws):
  q=np.r_[t,0.,0.,np.sqrt(1-t*t)];Dq=DD(q,ci)
  for w,ww in zip(ts,ws):
   if wt*ww<1e-19:omitted+=wt*ww;continue
   num+=5
   rr=np.sqrt(1-w*w)
   for u,vu in zip(lats,lws/2):
    Q=np.r_[w,rr*np.sqrt(1-u*u),0.,rr*u]
    V=np.zeros((48,48),complex);V[:24,:24]=Dq;V[24:,24:]=DD(Q,di)
    X,P=dress(V,GBB);vac+=P*wt*ww*vu
    pre=[(Y,P0,as0,bs0-GBA@Y@as0,-.5*np.einsum('ij,ji->',X@GBA@Y,GAB))for Y,P0,as0,bs0 in src]
    for j,sp in enumerate(pinset):
     for k,(rd,typ,sgn,ss) in enumerate(sp):
      qcur=(q,Q)[rd]
      pin=sumgam(ss,qcur,sgn)if typ==0 else sumE(ss,qcur,sgn)
      rrA,rrB,rrS=obs[j,k];rA=pin@rrA;rB=pin@rrB@X
      v=rA-rB@GBA;FF=np.zeros((4,4),complex)
      for ls,(Y,P0,as0,u0,tr) in enumerate(pre):
       M1=pin@rrS[ls]-rA@Y@as0-rB@u0
       FF+=P0*(v@Y@GAB@X@u0+tr*M1)
      vals[typ,j]+=P*spins(FF)*wt*ww*vu
 c1,c2,t1,t2,s1,s2=rows=responses(*vals)
 print('case',T,S,di,C,ci,s2*t1-s1*t2,c1*t2-c2*t1,rows,vals.tolist(),'sinkvac',vac,'omitted',omitted,'nodes',num,flush=True)


np.set_printoptions(precision=16)
calc(11,(0,0,0),1,(0,0,0),2)
print('guard',mr,mn,flush=True)

