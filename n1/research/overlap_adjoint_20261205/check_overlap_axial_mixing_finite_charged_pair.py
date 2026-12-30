import runpy,numpy as np,itertools as it
from pathlib import Path
from math import pi
m=runpy.run_path(str(Path(__file__).with_name('check_overlap_q_hessian.py')))
G=m['G'];Ga=m['Gamma'];I=m['I'];spec=m['spec'];vert=m['vert'];ordered=m['ordered']
N=4;V=N**4
sp=np.array(list(it.product(*[2*pi*(np.arange(N)+.5)/N]*4)))
gs=np.array(list(it.product(*[2*pi*np.arange(N)/N]*4)))
xp=np.zeros(4);yp=np.array([0,0,0,2]);plus=(I+Ga)/2;minus=(I-Ga)/2
def invD(p):
 w=3-np.sum(np.cos(p),axis=1)
 W=w[:,None,None]*I+1j*np.einsum('na,aij->nij',np.sin(p),G)
 return np.linalg.inv((I+W/np.sqrt(w*w+np.sum(np.sin(p)**2,axis=1))[:,None,None])/2)
def D1(p,k,mu):
 eo,Eo=spec(p+k);ei,Ei=spec(p);a=vert(p,k,mu)
 X=sum(Eo[s]@a@Ei[1-s] for s in range(2))*2/(eo+ei)[:,None,None]
 return Ga@X/2
def D2ord(p,k,l,mu,nu):
 E=[spec(p+k+l),spec(p+l),spec(p)];a,b=vert(p+l,k,mu),vert(p,l,nu)
 Y=np.zeros((len(p),4,4),complex)
 for r,s,t in it.product(range(2),repeat=3):
  inds=(r,s,t)
  if r==s==t:continue
  minor=1 if sum(inds)==1 else 0;j=inds.index(minor);u,v=[n for n in range(3) if n!=j]
  x=[(2*inds[n]-1)*E[n][0] for n in range(3)]
  d=2*(2*minor-1)/((x[j]-x[u])*(x[j]-x[v]))
  Y+=d[:,None,None]*(E[0][1][r]@a@E[1][1][s]@b@E[2][1][t])
 return Ga@Y/2
def D2(p,k,l,mu,nu):
 Y=D2ord(p,k,l,mu,nu)+D2ord(p,l,k,nu,mu)
 if mu==nu:
  eo,Eo=spec(p+k+l);ei,Ei=spec(p);t=p[:,mu]+(k[mu]+l[mu])/2
  a=Ga@(1j*np.sin(t)[:,None,None]*G[mu]-np.cos(t)[:,None,None]*I)
  Y+=Ga@sum(Eo[s]@a@Ei[1-s] for s in range(2))/(eo+ei)[:,None,None]
 return Y
def kernel(M,K,x,y):
 return np.mean(np.exp(1j*((sp+K)@x-sp@y))[:,None,None]*M,axis=0)
R0=invD(sp);S0=R0-I;z0=np.zeros(4)
Sxy=kernel(S0,z0,xp,yp);Syx=kernel(S0,z0,yp,xp)
tr=lambda a,b:np.trace(plus@a@minus@b)
W0=-1.5*tr(Sxy,Syx);print('W0',W0,flush=True)
def hat2(k):return 4*np.sum(np.sin(k/2)**2)
for sg in [1,-1]:
 P=np.array([0,0,0,sg*pi/2]);same=0j;distinct=0j;err=0
 for ik,k in enumerate(gs):
  l=P-k;den=hat2(k)*hat2(l)
  if den<1e-13:continue
  Q=np.array([[np.mean(ordered(sp,k,l,mu,nu)+ordered(sp,l,k,nu,mu)) for nu in range(4)]for mu in range(4)])
  err=max(err,np.max(abs((2*np.sin(k/2))@Q)),np.max(abs(Q@(2*np.sin(l/2)))))
  K,L=-k,-l;RI=invD(sp+K);RJ=invD(sp+L);RO=invD(sp+K+L)
  sdK=[-RI@D1(sp,K,mu)@R0 for mu in range(4)]
  sdL=[-RJ@D1(sp,L,nu)@R0 for nu in range(4)]
  Kxy=[kernel(x,K,xp,yp)for x in sdK];Kyx=[kernel(x,K,yp,xp)for x in sdK]
  Lxy=[kernel(x,L,xp,yp)for x in sdL];Lyx=[kernel(x,L,yp,xp)for x in sdL]
  for mu,nu in it.product(range(4),repeat=2):
   q=Q[mu,nu]
   if abs(q)<1e-15:continue
   seq=D1(sp+L,K,mu)@RJ@D1(sp,L,nu)+D1(sp+K,L,nu)@RI@D1(sp,K,mu)
   H=RO@(seq-D2(sp,K,L,mu,nu))@R0
   Hxy=kernel(H,K+L,xp,yp);Hyx=kernel(H,K+L,yp,xp)
   weight=3*q/den/(8*V)
   same+=weight*(tr(Hxy,Syx)+tr(Sxy,Hyx))
   distinct+=weight*(tr(Kxy[mu],Lyx[nu])+tr(Lxy[nu],Kyx[mu]))
  if ik%64==0:print('progress',sg,ik,same,distinct,flush=True)
 print('MODE',sg,'same',same,'distinct',distinct,'sum',same+distinct,'ratio',(same+distinct)/W0,'Ward',err,flush=True)
