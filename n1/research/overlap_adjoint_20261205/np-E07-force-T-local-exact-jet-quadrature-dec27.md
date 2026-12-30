# Exact differential jet for force local T quadrature (not a sign certificate)

Signed OpenAI Dot /root/944_ward_math. Companion to np-E07-force-mixed-stencil-ridge-stationary-target-dec27.md and its local numerical diagnostic. This replaces all symmetric finite differences by exact formal dual algebra in two independent variables p and q, with p²=q²=0. The stored components (v,p,q,pq) are the function, first partials, and mixed partial; ordinary multiplication and matrix products use their exact ordered product rule, and analytic scalar f uses (f(v),f'(v)p,f'(v)q,f'(v)pq+f''(v)pq). Therefore the integrand computation has no finite-difference truncation error. The executable uses binary64 evaluation, so rounding and quadrature error remain. All prior raw chart and color signs are unchanged. Direct ray terms are omitted by the proved T-only cancellation (§8 of earlier exact force note).

Experimental exact-jet midpoint values at N=4 and 8 are respectively 0.0055422435765141815 and 0.007853269128150469 (coefficient divided by C_A and g²). For N=8 the unsymmetrized integrand range is approximately [-0.13367568,0.38675836], and permutation symmetrized range [-0.002146653,0.08754416]; 1424 of 4096 symmetric midpoint samples are negative. In particular the Bianchi approach of proving a positive integrand pointwise does not carry over directly. The symmetrized integral is positive numerically but requires an integrated bound. A rigorous route can use annular partition, the exact jet evaluated by outward intervals and a high-order local quadrature remainder; the q^-2 soft bound proved in the force note makes the omitted inner ball O(delta²). No certificate yet, since explicit uniform constants and interval cubature were not performed. No canonical or physical NP conclusion.

```python

import numpy as np
from math import pi
import itertools as it
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 6
eps=float(sys.argv[2]) if len(sys.argv)>2 else 0.002
grid=-pi+(np.arange(N)+.5)*2*pi/N
k=np.array(list(it.product(grid,repeat=4)),float);npt=len(k)
I2=np.eye(2,dtype=complex);I4=np.eye(4,dtype=complex);Z=np.zeros((2,2),complex)
pauli=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]],complex),np.diag([1,-1]).astype(complex)]
gam=np.array([np.block([[Z,1j*s],[-1j*s,Z]]) for s in pauli]+[np.block([[Z,I2],[I2,Z]])])
G=np.diag([1,1,-1,-1]).astype(complex);Pp=(I4+G)/2;Pm=(I4-G)/2

class J:
 __array_priority__=10000
 def __init__(self,v,p=0,q=0,pq=0):
  if isinstance(v,J):self.x=v.x;return
  self.x=tuple(np.broadcast_to(z,np.shape(v)).astype(np.result_type(v,p,q,pq),copy=True) for z in (v,p,q,pq))
 @property
 def shape(self):return self.x[0].shape
 def __getitem__(self,i):return J(*(v[i] for v in self.x))
 def __setitem__(self,i,o):
  o=J(o)
  for a,b in zip(self.x,o.x):a[i]=b
 def __neg__(self):return J(*[-a for a in self.x])
 def __add__(self,o):
  o=J(o);return J(*[a+b for a,b in zip(self.x,o.x)])
 __radd__=__add__
 def __sub__(self,o):return self+-J(o)
 def __rsub__(self,o):return J(o)+-self
 def __mul__(self,o):return self._bilin(o,np.multiply)
 __rmul__=__mul__
 def _bilin(self,o,fn):
  a,b,c,d=self.x;e,f,g,h=J(o).x
  return J(fn(a,e),fn(b,e)+fn(a,f),fn(c,e)+fn(a,g),fn(d,e)+fn(b,g)+fn(c,f)+fn(a,h))
 def __matmul__(self,o):return self._bilin(o,np.matmul)
 def __rmatmul__(self,o):return J(o)._bilin(self,np.matmul)
 def app(self,f,df,ddf):
  v,p,q,pq=self.x;return J(f(v),df(v)*p,df(v)*q,df(v)*pq+ddf(v)*p*q)
 def __truediv__(self,o):return self*J(o).app(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3)
 def __rtruediv__(self,o):return J(o)/self
 def __pow__(self,p):return self.app(lambda x:x**p,lambda x:p*x**(p-1),lambda x:p*(p-1)*x**(p-2))
 def __array_ufunc__(self,ufunc,method,*inputs,**kw):
  assert method=='__call__' and not kw
  op={np.add:'__add__',np.subtract:'__sub__',np.multiply:'__mul__',np.true_divide:'__truediv__',np.matmul:'__matmul__',np.power:'__pow__'}
  if ufunc in op:
   a,b=inputs;return getattr(J(a),op[ufunc])(b)
  a=J(inputs[0])
  if ufunc==np.sin:return a.app(np.sin,np.cos,lambda x:-np.sin(x))
  if ufunc==np.cos:return a.app(np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x))
  if ufunc==np.exp:return a.app(np.exp,np.exp,np.exp)
  if ufunc==np.sqrt:return a**.5
  if ufunc==np.negative:return -a
  raise NotImplementedError(ufunc)
def E(s,*v):
 if not any(isinstance(a,J)for a in v):return np.einsum(s,*v)
 pos=[i for i,a in enumerate(v) if isinstance(a,J)]
 def val(ix):
  vv=list(v)
  for i,j in zip(pos,ix):vv[i]=vv[i].x[j]
  return np.einsum(s,*vv)
 out=[]
 for want in range(4):
  a=0
  for ix in it.product(range(4),repeat=len(pos)):
   if sum(i&1 for i in ix)==(want&1) and sum((i>>1)&1 for i in ix)==(want>>1):a=a+val(ix)
  out.append(a)
 return J(*out)
def S(a,axis=None):
 if not isinstance(a,J):return np.sum(a,axis=axis)
 return J(*(np.sum(v,axis=axis)for v in a.x))

def cb(x):return x[...,None,None] if isinstance(x,J) else np.asarray(x)[...,None,None]
def pm(q):
  ss=np.sin(q);ww=S(1-np.cos(q),axis=-1)-1
  om=np.sqrt(ww**2+S(ss**2,axis=-1))
  H=G@(cb(ww)*I4+1j*E('ni,ijk->njk',ss,gam))
  P=(I4+H/cb(om))/2;d=(1+ww/om)/2
  return P,om,d
def V(out,inp,nu):
 t=(out[:,nu]+inp[:,nu])/2
 return G@(-1j*cb(np.sin(t))*I4+cb(np.cos(t))*gam[nu])
def V2(out,inp,nu,mu):
 if nu!=mu:return np.zeros((npt,4,4),complex)
 t=(out[:,nu]+inp[:,nu])/2
 return G@(-.5*cb(np.cos(t))*I4+.5j*cb(np.sin(t))*gam[nu])
def dP(out,inp,Vmat):
 Po,wo,_=pm(out);Pi,wi,_=pm(inp)
 return ((I4-Po)@Vmat@Pi+Po@Vmat@(I4-Pi))/cb(wo+wi)
def ddP_BA(k,p,q,nu,mu):
 out=k+p+q;mid=k+p;inp=p+np.zeros_like(k)
 Po,wo,_=pm(out);Pi,wi,_=pm(inp);Pt,wt,_=pm(mid)
 HB=V(out,mid,mu);HA=V(mid,inp,nu)
 W=dP(out,inp,V2(out,inp,nu,mu))
 mats=[Po,Pt,Pi];ws=[wo,wt,wi]
 for signs in it.product([1,-1],repeat=3):
  if signs.count(1)==0 or signs.count(1)==3:continue
  ps=[m if sg==1 else I4-m for m,sg in zip(mats,signs)]
  en=[sg*w for sg,w in zip(signs,ws)]
  if signs.count(1)==1:
   j=signs.index(1);r=[i for i in range(3)if i!=j];co=1/((en[j]-en[r[0]])*(en[j]-en[r[1]]))
  else:
   j=signs.index(-1);r=[i for i in range(3)if i!=j];co=-1/((en[j]-en[r[0]])*(en[j]-en[r[1]]))
  W=W+cb(co)*(ps[0]@HB@ps[1]@HA@ps[2])
 return W
def ua(q,p,nu):
 out=q+p;inp=p+np.zeros_like(q)
 Po,wo,d=pm(out);Pi,wi,_=pm(inp);X=Pi@Pm
 local=Pm@dP(out,inp,V(out,inp,nu))@X/cb(d)
 # hard ray; derivative only of Pi upper at p0, path amplitude frozen
 path=1j/(8*np.sin(q[:,nu]/2))
 ray=Po@Pp@X*cb(path/d)
 return local
def uab(k,p,q,nu,mu):
 out=k+p+q;mid=k+p;inp=p+np.zeros_like(k)
 _,_,d=pm(out);Pi,_,_=pm(inp);X=Pi@Pm
 a=ua(k,p,nu)
 mat=ddP_BA(k,p,q,nu,mu)@X+dP(out,mid,V(out,mid,mu))@a
 return Pm@mat/cb(d)
def force1(kk):
 h=2*np.sin(kk/2);c=np.cos(kk/2)
 return c[:,:,None]*((S(h**4,axis=1)[:,None,None]*np.eye(4)[None])-h[:,:,None]*h[:,None,:]**3)/4
def H0(kk):
 return S(4*np.sin(kk/2)**2,axis=1)
def phase_plaquette(kk,g,mu,nu):
 # scalar linear path with polarization g
 y=np.zeros(4);out=np.zeros(npt,complex)
 for d,t in [(mu,1),(nu,1),(mu,-1),(nu,-1)]:
  mid=y.copy();mid[d]+=t/2
  if d==g:out=out+t*np.exp(1j*kk@mid)
  y[d]+=t
 return out
def mix_plaquette(k1,k2,g1,g2,mu,nu):
 y=np.zeros(4);a=[];b=[]
 for d,t in [(mu,1),(nu,1),(mu,-1),(nu,-1)]:
  mid=y.copy();mid[d]+=t/2
  a.append(t*np.exp(1j*k1@mid) if d==g1 else np.zeros(npt,complex))
  b.append(t*np.exp(1j*k2@mid) if d==g2 else np.zeros(npt,complex));y[d]+=t
 return .5*sum(a[r]*b[t]-b[r]*a[t] for r in range(4) for t in range(r+1,4))
def Kprime(k,q,mu):
 # additive H_loc derivative per ad(T_B) block (output k+q,input k)
 k1=-k-q;k2=k;kk=q+np.zeros_like(k);out=k+q
 H=J(np.zeros((npt,4,4),complex))
 for r,s in it.combinations(range(4),2):
  F0=phase_plaquette(kk,mu,r,s)
  F1=[phase_plaquette(k1,l,r,s) for l in range(4)]
  F2=[phase_plaquette(k2,l,r,s) for l in range(4)]
  M1=[mix_plaquette(kk,k1,mu,l,r,s) for l in range(4)]
  M2=[mix_plaquette(kk,k2,mu,l,r,s) for l in range(4)]
  for a in range(4):
   for b in range(4):
    H[:,a,b]+=-F0*mix_plaquette(k1,k2,a,b,r,s)+F1[a]*M2[b]-F2[b]*M1[a]
 # relative gauge fixing derivative minus log conversion
 hi=2*np.sin(k/2);ho=2*np.sin(out/2)
 for nu in range(4):
  for n in range(4):
   if nu==mu:H[:,nu,n]+=-1j*np.exp(1j*k[:,nu]/2)*hi[:,n]-.5*hi[:,mu]*hi[:,n]
   if n==mu:H[:,nu,n]+=-1j*ho[:,nu]*np.exp(-1j*out[:,n]/2)+.5*ho[:,nu]*ho[:,mu]
 return H
def proj(mat,kap):
 target=(gam[1] if kap==0 else gam[0]@gam[1]@gam[2])@Pm
 return np.real(E('ij,nij->n',target.conj(),mat))/2
def fullab(kap,p,q,mu):
 # D1 E'' term, color +C_A; bare local projected matrix
 D1=force1(k);G0=1/H0(k);T=J(np.zeros((npt,4,4),complex))
 for n in range(4):
  e=uab(k,p,q,n,mu)
  Dgam=E('ni,ijk->njk',D1[:,:,n],gam)
  T+=cb(G0)*(Dgam@e)
 # covariance derivative color (-C_A) x C'_B=-G H' G => +C_A H'
 out=k+q;Dout=force1(out)
 B=Kprime(k,q,mu)
 mat=E('nij,njk->nik',Dout,B)
 Gtot=G0/H0(out)
 C=J(np.zeros((npt,4,4),complex))
 for n in range(4):
  e=ua(-k,p,n);Dgam=E('ni,ijk->njk',mat[:,:,n],gam)
  C+=cb(Gtot)*(Dgam@e)
 # complex spin projection up to real expectation; external derivatives each 1/i gives - sign
 target=(gam[1] if kap==0 else gam[0]@gam[1]@gam[2])@Pm
 return np.array([E('ij,nij->n',target.conj(),v).x[3]/2 for v in [T,C]])

tot=np.zeros(npt)
for kap in (0,2):
 p=J(np.zeros(4),p=np.eye(4)[kap])
 acc=np.zeros((2,npt),complex)
 for rho,mu,sg in [(0,1,1),(1,0,-1)]:
  q=J(np.zeros(4),q=np.eye(4)[rho])
  v=fullab(kap,p,q,mu)
  acc+=sg*v*(-.5)
 tot+=acc.real.sum(axis=0)
 h=2*np.sin(k/2);c=np.cos(k/2)
 aa=np.zeros((npt,4,4),complex)
 for nu,n,qcoef in [(0,1,-h[:,1]**2*c[:,1]*(10-3*h[:,0]**2)/16),(1,0,h[:,0]**2*c[:,0]*(10-3*h[:,1]**2)/16)]:
  aa+=cb(qcoef/H0(k))*(gam[nu]@(ua(k,p,n).x[1]/1j))
 print(kap, acc.real.mean(axis=1),proj(aa,kap).mean())
 tot-=proj(aa,kap)
a=tot.reshape([N]*4)
sym=sum(a.transpose(p) for p in it.permutations(range(4)))/24
print("raw",a.min(),a.max(),np.mean(a), "sym",sym.min(),sym.max(),(sym<0).sum(), np.unravel_index(np.argmin(sym),sym.shape))

```
