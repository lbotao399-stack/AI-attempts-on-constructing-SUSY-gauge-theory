import numpy as np
from itertools import product
L=3;m=5
r=np.array(list(product(range(-(L//2),L//2+1),repeat=4)))
I=np.eye(2,dtype=complex)
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
def graph(v):
 return -np.einsum('j,jab->ab',v[:3],pauli)-1j*v[3]*I

def data(p):
 q=(p+2*np.pi*r)/L
 k=-1+np.sum(1-np.cos(q),axis=1)
 si=np.sin(q);s2=np.sum(si**2,axis=1);om=np.sqrt(k*k+s2)
 zero=np.linalg.norm(q,axis=1)==0
 denom=np.where(k<0,np.divide(s2,om-k,out=np.zeros_like(s2),where=om!=k),om+k)
 v=np.divide(si,denom[:,None],out=np.zeros_like(si),where=denom[:,None]!=0)
 d=1/(1+np.sum(v*v,axis=1));d[zero]=0
 h=np.prod(np.sinc(L*q/(2*np.pi))/np.sinc(q/(2*np.pi)),axis=1)
 t=L**(-.5)*h**m
 t[np.abs(t)<1e-13]=0
 vh=np.einsum('r,ri->i',t*t,v)
 return v,d,t,vh,zero
n=0;err=0;lo=100.
for p in [np.zeros(4),np.full(4,np.pi/4),np.array([.1,-.2,.3,.4]),np.array([2.8,-2.5,.1,.2]),np.full(4,1e-5)]:
 v,d,t,vh,zero=data(p)
 Pplus=np.zeros((len(r)*2,len(r)*2),complex)
 Pminus=Pplus.copy();S=np.hstack([a*I for a in t])
 for i in range(len(r)):
  J=slice(2*i,2*i+2)
  Pplus[J,J]=np.sqrt(d[i])*I
  Pminus[J,J]=I if zero[i] else np.sqrt(d[i])*graph(v[i])
 if any(zero):
  Hp=I;Hm=np.zeros((2,2),complex)
 else:
  dh=1/(1+vh@vh);Hp=-np.sqrt(dh)*graph(vh).conj().T;Hm=np.sqrt(dh)*I
 for z in (-.2,0.,.3):
  Sz=np.exp(z/2)*S
  A=np.block([[Pplus,Sz.conj().T@Hp],[Sz@Pminus,Hm]])
  _,actual=np.linalg.slogdet(A)
  if any(zero):
   formula=-2*np.log(L)+2*z+np.sum(np.log(d[~zero]))
  else:
   formula=np.sum(np.log(d))-np.log(dh)+2*(np.log1p(np.exp(z)*(vh@vh))-np.log1p(vh@vh))
  # exact physical adjoint multiplicity 3
  delta=abs(3*actual-3*formula)
  assert delta<1e-10,(p,z,delta)
  lo=min(lo,np.linalg.eigvalsh(A@A.conj().T)[0]);err=max(err,delta);n+=1
print(n,'actual L0=3 m0=5 Wilson alias compression matrix checks, max log error',err,'min sampled Gram eigenvalue',lo,'PASS')
