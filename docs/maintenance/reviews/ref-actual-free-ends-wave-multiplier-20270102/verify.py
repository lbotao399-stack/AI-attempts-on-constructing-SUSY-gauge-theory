import numpy as np
from itertools import product
L=3;m=5;r=np.array(list(product(range(-1,2),repeat=4)));R=len(r);n=2*R
I=np.eye(2,dtype=complex)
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
 def ends(z):
  Sz=np.exp(z/2)*S
  AF=np.block([[np.eye(n),np.zeros((n,n))],[np.zeros((2,n)),Sz]])
  AG=np.block([[Sz.conj().T,np.zeros((n,2))],[np.zeros((2,2)),I]])
  A=np.hstack([AF@Pcomp, AG@Hperp]);Ai=np.linalg.inv(A)
  return Hperp@Ai[-2:,:]@AF,Pcomp@Ai[:-2,:]@AG@H
 ep0,eh0=ends(0.)
 for z in (-.2,.2):
  ep,eh=ends(z);ratio=np.exp(z/2)/(dh+np.exp(z)*(1-dh))
  e=max(np.max(np.abs(ep-ratio*ep0)),np.max(np.abs(eh-ratio*eh0)));err=max(err,e)
  assert e<1e-10
  for j in range(R):
   ids=[2*j,2*j+1,n+2*j,n+2*j+1]
   a=np.linalg.svd(ep[:,ids],compute_uv=False);b=np.linalg.svd(eh[ids,:],compute_uv=False)
   assert np.max(np.abs(a-b))<1e-10
   if not any(zero):
    mag=abs(t[j])*np.exp(z/2)*np.sqrt(1+v[j]@v[j])*np.sqrt(1+vh@vh)/(1+np.exp(z)*(vh@vh))
    assert np.max(np.abs(a[:2]-mag))<1e-10
   N+=1
print(N,'actual L0=3,m0=5 all-alias particle/hole block checks; max full multiplier error',err,'PASS')
