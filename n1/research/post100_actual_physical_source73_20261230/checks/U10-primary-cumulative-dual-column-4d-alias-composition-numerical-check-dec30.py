# Numerical supporting fixture only; analytic identity is 1592a49f.
import numpy as np,itertools
pairs=list(itertools.combinations(range(4),2))
aliases=np.array(list(itertools.product(range(3),repeat=4)))
rng=np.random.default_rng(217)
def d1(p):
 q=np.exp(1j*p)-1
 D=np.zeros((6,4),complex)
 for a,(i,j) in enumerate(pairs):D[a,j]=q[i];D[a,i]=-q[j]
 return D
def filt(p,L,J=4):
 box=np.mean(np.exp(1j*p[:,None]*np.arange(-(L//2),L//2+1)),axis=1)
 b=np.prod(box)**J
 e=np.sum(np.exp(1j*p[:,None]*np.arange(L)),axis=1)
 return b,b*e,b*np.array([e[i]*e[j] for i,j in pairs])
def G0(p):
 q=np.exp(1j*p)-1
 return np.ones(4)/np.sum(abs(q)**2)
def G1(p):
 out=np.ones(4)/22
 for l in aliases:
  k=(p+2*np.pi*l)/3
  b,f1,f2=filt(k,3)
  out+=abs(f1)**2*G0(k)/81
 return out
def G2(p):
 out=np.ones(4)/22
 for l in aliases:
  q=(p+2*np.pi*l)/3
  b,f1,f2=filt(q,3)
  out+=abs(f1)**2*G1(q)/81
 return out
def specs(p,G):
 q=np.exp(1j*p)-1
 rho=np.sum(abs(q)**2/G)
 H=np.diag([1/(G[i]*G[j]*rho) for i,j in pairs]);D=d1(p)
 Pi=H@D@np.diag(G)@D.conj().T
 return rho,H,D,Pi
def T(k,p,Gf,Gc,L):
 rf,Hf,Df,Pif=specs(k,Gf)
 rc,Hc,Dc,Pic=specs(p,Gc)
 b,f1,f2=filt(k,L)
 Y=L**-4 * abs(b)**2 * rc/rf
 return L**-4*(Hf@Df@np.diag(Gf)*np.conj(f1)[None,:]@Dc.conj().T+Y*np.diag(np.conj(f2))@(np.eye(6)-Pic))
emax=0; n=0
for t in range(7):
 p=rng.uniform(-2.8,2.8,4); Gc=G2(p)
 for it in range(25):
  l1=rng.integers(0,3,4);l2=rng.integers(0,3,4)
  q=(p+2*np.pi*l1)/3;k=(q+2*np.pi*l2)/3
  Gmid=G1(q); Gfine=G0(k)
  a=T(k,q,Gfine,Gmid,3);b=T(q,p,Gmid,Gc,3);c=T(k,p,Gfine,Gc,9)
  err=np.max(np.abs(a@b-c)); emax=max(emax,err);n+=1
  assert err<2e-12,err
print("Numerical alias composite fixtures",n,"max abs",emax)
