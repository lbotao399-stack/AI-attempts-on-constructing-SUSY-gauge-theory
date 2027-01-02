import numpy as np
from itertools import product
L=3;m=5;r=np.array(list(product(range(-1,2),repeat=4)));R=len(r);n=2*R
I=np.eye(2,dtype=complex);Pminus=np.diag([0,0,1,1])
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
def graph(v):return -np.einsum('j,jab->ab',v[:3],pauli)-1j*v[3]*I
N=0;err=0
for p in [np.zeros(4),np.full(4,np.pi/4),np.array([.1,-.2,.3,.4]),np.array([2.8,-2.5,.1,.2]),np.full(4,1e-5)]:
 q=(p+2*np.pi*r)/L;k=-1+np.sum(1-np.cos(q),axis=1)
 si=np.sin(q);s2=np.sum(si**2,axis=1);om=np.sqrt(k*k+s2)
 zero=np.linalg.norm(q,axis=1)==0
 denom=np.where(k<0,np.divide(s2,om-k,out=np.zeros_like(s2),where=om!=k),om+k)
 v=np.divide(si,denom[:,None],out=np.zeros_like(si),where=denom[:,None]!=0)
 d=1/(1+np.sum(v*v,axis=1));d[zero]=0
 hp=np.prod(np.sinc(L*q/(2*np.pi))/np.sinc(q/(2*np.pi)),axis=1)
 t=L**(-.5)*hp**m;t[np.abs(t)<1e-13]=0
 vh=np.einsum('r,ri->i',t*t,v);Zf=graph(vh)
 Pp=np.zeros((n,n),complex);Pm=Pp.copy()
 for i in range(R):
  J=slice(2*i,2*i+2)
  Pp[J,J]=np.sqrt(d[i])*I;Pm[J,J]=I if zero[i] else np.sqrt(d[i])*graph(v[i])
 if any(zero):
  dh=0.;Hperp=np.vstack([I,np.zeros((2,2))]);UH=np.vstack([np.zeros((2,2)),I])
 else:
  dh=1/(1+vh@vh);Hperp=np.sqrt(dh)*np.vstack([-Zf.conj().T,I]);UH=np.sqrt(dh)*np.vstack([I,Zf])
 H=UH@UH.conj().T;Pcomp=np.vstack([Pp,Pm]);S=np.hstack([a*I for a in t])
 for z in (-.2,0.,.2):
  Sz=np.exp(z/2)*S
  AF=np.block([[np.eye(n),np.zeros((n,n))],[np.zeros((2,n)),Sz]])
  AG=np.block([[Sz.conj().T,np.zeros((n,2))],[np.zeros((2,2)),I]])
  A=np.hstack([AF@Pcomp, AG@Hperp]);Ai=np.linalg.inv(A)
  T=Hperp@Ai[-2:,:];Y=-T@AG@H
  F=(np.exp(z)-1)/(dh+np.exp(z)*(1-dh))
  pred=F*(np.eye(4)-H)@Pminus@H
  e=np.max(np.abs(Y-pred));err=max(err,e);assert e<1e-10
  if any(zero):
   i=np.flatnonzero(zero)[0];J=slice(2*i,2*i+2);Jm=slice(n+2*i,n+2*i+2)
   Ep=T@AF;Eh=Pcomp@Ai[:-2,:]@AG@H
   tz=np.exp(z/2)*L**(-.5)
   assert np.max(np.abs(Ep[:2,J]-I/tz))<1e-10
   assert np.max(np.abs(Eh[Jm,2:]-I/tz))<1e-10
   slope=L**4*(1/tz/L**2)**2
   assert abs(slope-L*np.exp(-z))<1e-10
  N+=1
print(N,'actual L0=3,m0=5 free wave graph and principal inverse checks; max error',err,'PASS')
