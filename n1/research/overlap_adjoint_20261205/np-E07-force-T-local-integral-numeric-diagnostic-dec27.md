# Force local T integral numerical diagnostic
Signed OpenAI Dot /root/944_ward_math. Research only. This is a binary64 midpoint quadrature and symmetric finite-difference evaluation of the exact bare integral formula in np-E07-force-mixed-stencil-ridge-stationary-target-dec27.md §§6–8. It is NOT interval-certified, no numerical nonperturbative coefficient or canonical grade claim. The bare stencil and projector/gauge vertices are independently specified; chart conversion, color and normalization signs are explicit. The surviving direct ray terms are S-only by exact representation argument, so T can be evaluated omitting them (the toggles below check this).

The code uses additive link logs throughout. The local gauge-completion background derivative is converted from left-relative chart to additive by subtracting C_B^* R0R0^*+R0R0^* C_B with C_B a=1/2[a,B]. Hloc derivative in additive variables is directly the trilinear Wilson action polarization. Take column Γ=diag(1,1,−1,−1), P_- at zero. The divided differences of the sign projector use only gapped Wilson bands: for exactly one positive eigenvalue the second divided difference is the positive reciprocal two opposite differences; for exactly one negative it is the negative reciprocal. Equal same-sign eigenvalues cause no division.

Color bookkeeping for external B color c, raw a color b: the D2(B,a) open first derivative contraction [F,T_b]·[T_b,X] = −C_A F·X. For the mixed open second derivative with raw D1, only order T_B T_a survives (T_a nearest raw repeated index is zero), giving +C_A. In additive links H_{aB} has 1/2 weight on this color ordering. Covariance derivative is −G K'_B G, its ad(B) color contraction against raw/open fields is −C_A, so compute +C_A D1 G K'_B G times the open. Thus reported mixedopen and covariance are to ADD, and D2 is to SUBTRACT, before multiplying by C_A. The physical raw coefficient in g_phys² units is C_A times their sum. External F01 comes from (partial_{q0}B_1−partial_{q1}B_0)/(2i), spin affine from partial_{pκ}/i. The final T is the sum of gamma1 projection at κ0 and gamma012 projection at κ2.

Exact run diagnostics:
```
N6 eps .002:
 kap0 mixedopen .00057600, cov .00259095, D2 raw -.0005512605
 kap2 mixedopen -.00182067, cov .00971298, D2 raw .0041143907
 T/C_A (with g² stripped) ≈ .0074961
N8 eps .002:
 kap0 mixedopen .00032301, cov .00249345, D2 raw -.0010685975
 kap2 mixedopen -.00153266, cov .00991622, D2 raw .0044153885
 T/C_A ≈ .0078532
N10 eps .001:
 kap0 mixedopen .00016020, cov .00240828, D2 raw -.0013107684
 kap2 mixedopen -.00134714, cov .00997887, D2 raw .0045732260
 T/C_A ≈ .0079379
N12 eps .001 (all rays omitted):
 kap0 mixedopen .00020777, cov -.00033405, D2 raw -.0037422246
 kap2 mixedopen -.00137109, cov .01269407, D2 raw .0069656214
 T/C_A ≈ .0079733
```
The ray toggles at N6 .002: remove it only in covariance, T sum .00015414+.01214980=.01230394 unchanged from .00259095+.00971298. Remove it only in mixed open response, T sum .00054354−.00178820=−.00124466 unchanged from .000576−.00182067. Thus S-only property matches numerical gauge/spin parity. The exact representation argument in force note §8 supplies it rigorously. Momentum soft tails and sign require a direct certified bound to regard +.00797 as rigorous sign or magnitude; these convergence samples alone are not that.

Run with OPENBLAS_NUM_THREADS=1 python script.py N eps, or use standard input. Optional ray off switch replaces final return local+ray in ua by return local. 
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
def cb(x):return np.asarray(x)[...,None,None]
def pm(q):
  ss=np.sin(q);ww=np.sum(1-np.cos(q),axis=-1)-1
  om=np.sqrt(ww**2+np.sum(ss**2,axis=-1))
  H=G@(cb(ww)*I4+1j*np.einsum('ni,ijk->njk',ss,gam))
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
  W+=cb(co)*(ps[0]@HB@ps[1]@HA@ps[2])
 return W
def ua(q,p,nu):
 out=q+p;inp=p+np.zeros_like(q)
 Po,wo,d=pm(out);Pi,wi,_=pm(inp);X=Pi@Pm
 local=Pm@dP(out,inp,V(out,inp,nu))@X/cb(d)
 # hard ray; derivative only of Pi upper at p0, path amplitude frozen
 path=1j/(8*np.sin(q[:,nu]/2))
 ray=Po@Pp@X*cb(path/d)
 return local+ray
def uab(k,p,q,nu,mu):
 out=k+p+q;mid=k+p;inp=p+np.zeros_like(k)
 _,_,d=pm(out);Pi,_,_=pm(inp);X=Pi@Pm
 a=ua(k,p,nu)
 mat=ddP_BA(k,p,q,nu,mu)@X+dP(out,mid,V(out,mid,mu))@a
 return Pm@mat/cb(d)
def force1(kk):
 h=2*np.sin(kk/2);c=np.cos(kk/2)
 return c[:,:,None]*((np.sum(h**4,axis=1)[:,None,None]*np.eye(4)[None])-h[:,:,None]*h[:,None,:]**3)/4
def H0(kk):
 return np.sum(4*np.sin(kk/2)**2,axis=1)
def phase_plaquette(kk,g,mu,nu):
 # scalar linear path with polarization g
 y=np.zeros(4);out=np.zeros(npt,complex)
 for d,t in [(mu,1),(nu,1),(mu,-1),(nu,-1)]:
  mid=y.copy();mid[d]+=t/2
  if d==g:out+=t*np.exp(1j*kk@mid)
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
 H=np.zeros((npt,4,4),complex)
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
 return np.real(np.einsum('ij,nij->n',target.conj(),mat)).mean()/2
def fullab(kap,p,q,mu):
 # D1 E'' term, color +C_A; bare local projected matrix
 D1=force1(k);G0=1/H0(k);T=np.zeros((npt,4,4),complex)
 for n in range(4):
  e=uab(k,p,q,n,mu)
  Dgam=np.einsum('ni,ijk->njk',D1[:,:,n],gam)
  T+=cb(G0)*(Dgam@e)
 # covariance derivative color (-C_A) x C'_B=-G H' G => +C_A H'
 out=k+q;Dout=force1(out)
 B=Kprime(k,q,mu)
 mat=np.einsum('nij,njk->nik',Dout,B)
 Gtot=G0/H0(out)
 C=np.zeros_like(T)
 for n in range(4):
  e=ua(-k,p,n);Dgam=np.einsum('ni,ijk->njk',mat[:,:,n],gam)
  C+=cb(Gtot)*(Dgam@e)
 # complex spin projection up to real expectation; external derivatives each 1/i gives - sign
 target=(gam[1] if kap==0 else gam[0]@gam[1]@gam[2])@Pm
 return np.array([np.einsum('ij,nij->n',target.conj(),v).mean()/2 for v in [T,C]])
for kap in (0,2):
 p=np.zeros(4);p[kap]=eps
 acc=np.zeros(2,complex)
 for rho,mu,sg in [(0,1,1),(1,0,-1)]:
  q=np.zeros(4);q[rho]=eps
  v=fullab(kap,p,q,mu)-fullab(kap,p,-q,mu)-fullab(kap,-p,q,mu)+fullab(kap,-p,-q,mu)
  acc+=sg*v*(-1/(8*eps**2))
 print("kap",kap,"N",N,"eps",eps,"mixedopen,cov",acc,flush=True)
 # quick D2 direct term use actual radial symbol and first open derivative
 h=2*np.sin(k/2);c=np.cos(k/2)
 aa=np.zeros((npt,4,4),complex)
 for nu,n,qcoef in [(0,1,-h[:,1]**2*c[:,1]*(10-3*h[:,0]**2)/16),(1,0,h[:,0]**2*c[:,0]*(10-3*h[:,1]**2)/16)]:
  aa+=cb(qcoef/H0(k))*(gam[nu]@((ua(k,p,n)-ua(k,-p,n))/(2j*eps)))
 print("D2 raw before minusCA",proj(aa,kap),flush=True)

```
Signed /root/944_ward_math.
