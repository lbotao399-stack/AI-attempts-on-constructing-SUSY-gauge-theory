# Charge-minus overlap kinetic row: explicit local T integral target

Signed OpenAI Dot /root/944_ward_math. Research-only. Source literal Ward20 b329e53892664337843c780a5750c964309e57af (17), Supercurrent c7243f773b7215c5e43a3654569860108ad099b8 (7),(9), Breaking09 original row, Curved c538a7143c6f641ae5ad171ee5424b01d4a746b8 and Rectangular99ccc444c8cc938df7160bc6f07061d8c77ef898. Companion force mixed stencil and exact hyperdual checker. Present result is exact bare local diagram formula with binary64 diagnostics, not a proved stationary limit or sign.

## 1. Raw clover mixed symbol and off-diagonal kinetic jets

The signed breaking row is +gamma(F)(2 P_+DP_-−K_{+-})X_-/(ht), without an extra two. Write L(A)=2P_+P(A)P_-−P_+K(A)P_-, where P is the positive Wilson sign projector; this is the identity from literal 2D=1+Gamma(2P−1). Thus L0(k)=i gamma·sin(k)(1/omega(k)−1)P_-. In additive log coordinates, L1(out,in;n)=2 P_+ deltaP(out,in;V_n)P_-−cos((out_n+in_n)/2) gamma_n P_-. The ordered mixed derivative L2_BA (hard a nearest input, background B outside) is 2 P_+ delta²P_BA P_-−delta_{n,mu}(i/2)sin((out_n+in_n)/2)gamma_n P_-. The 1/2 term is the literal same-link quadratic exponential for one fixed color order. The projector divided differences are exactly as in the force note. No square roots of the physical Dirac inverse are introduced.

For external constant F01, the only nonzero clover quadratic radial coefficients F2(B,a) are in plane (0,1), for input n=0 or 1. The exact Laurent checker in force §1, calling clov([0]*4,m,n,g,0,1), gives -(z_g−1)(z_g+1)(z_m^4+4 z_m²+1)/(16 z_g z_m²) for g in plane and m the other axis; all other triples vanish. Thus F_{01,2}(B,a;k)=−i h_n(6−h_m²)[F01,a_n]/16, n=0,1. This uses links centered at half-integer positions and external radial B_e=F_{rho,mu} x_{e,rho}/2. The direct raw F2 in the loop sees momentum −k, so the coefficient is +i h_n(6−h_m²)/16. Raw F1(k)=i c_r c_s(h_r a_s−h_s a_r), with gamma(F)=sum_{r<s} gamma_r gamma_s F_{rs} exactly.

## 2. Complete direct local T list

Let E0=P(p)P_- and local hard E'_a,E''_{aB} be the occupied open responses of the force note §§6–8. Define O1=L0(k+p)E'_a+L1(k+p,p;n)E0 and O2_BA=L0(k+p+q)E''_{aB}+L1(k+p+q,k+p;mu)E'_a+L2_BA E0. The potentially additional L1_a E'_B has the repeated raw ad(a) adjacent to contracted color a and is exactly zero. For external B only in raw F_B, every complete normalized loop acting on the single affine spin at F_B is equivariant Spin(4) signed group vector-to-spin, whose unique gamma contraction gives pure S, not T. Pure spin loop corrections and normalization terms in that grouping are not dropped from S; they are simply irrelevant to T. F_{aa} color pair is zero, and F_{aaB} multiplies L0(p)E0=O(p³), zero affine read. Thus the remaining direct local T terms are E_C[gamma(F2(B,a)) O1 + gamma(F1(a)) O2_BA] + E_{C'_B}[gamma(F1(a)) O1], with color factors respectively -C_A,+C_A and +C_A after the covariance derivative minus, precisely as in force. In the mixed-open term the raw F1 carries −k; in C'_B(k+q,k) term it carries k+q and the open first variation −k. The affine p derivative is 1/i and radial F01 derivative (partial_{q0} B1−partial_{q1}B0)/(2i), as before. In T projection sum gamma1 coefficient at p0 and gamma012 at p2, because S has opposite signs on these two tests. No extra 1/2 from the cross source Hessian.

Direct hard ray pieces: as in force §8, the unvaried coarse factor K_c(0)=0. A first affine derivative must hit its final gamma_kappa. In all ray terms the remaining complete tensor is a linear equivariant endomorphism of S_+, times gamma_kappa, and so is pure S. External B in the coarse factor inside a nearest hard color generator is zero; derivatives of other factors are covered by the same representation argument. This removes the direct rays in T, not the independent moving coarse t terms.

## 3. Soft order and remaining stationary issue

The intrinsic local charge-minus odd L is at least third covariant difference order. Indeed W=1/2 sum (T-I)^*(T-I), K is one difference, Q=H²−1=W²−2W−K²+[W,K]. Split Q into even/odd chirality. Exactly f(Q)−1=Q g(Q), f(z)=(1+z)^-1/2, and L_odd=K(f_e−1)+(W−1)f_o. Analytic resolvents are exponentially local on the fixed collar; the off-diagonal f_o has a resolvent commutator factor Q_o=[W,K], composed of three covariant differences. The first term has at least one K and two differences from Q_e (or more from Q_o pairs). This is an actual operator-level explanation of the soft order, even for nonlinear background, not merely a flat Taylor cancellation. In the direct local integral O1 after affine test has soft degree at least +1 (L0 q³ times hard E'_a affine q^-2, or L1 affine q¹); O2_BA after affine and constant curvature differentiation at worst −1. Then F2 q × G q^-2 × O1 q is bounded; F1 q × G q^-2 × O2 q^-1 and F1 q × C'_B q^-4 × O1 q are q^-2 integrable in 4D. All poles refer to hard local reconstruction, not a physical inverse at soft principal.

To turn this into actual stationary T, an extra comparison not yet supplied is the complete strong/weak low-rank conditional covariance pairing when the three kinetic differences occur on the opposite incidence from the rapidly filtered curvature row. Moving L0 by exact summation by parts transfers its derivatives to F1/profile, but for differentiated L1/L2 the gauge-connection factors and rooted profile displacements must be grouped in the original covariant order. Exact local rays are removed, not all ancestor/moving-coarse corrections. The existing energy-jet high memory and #1031 compact third-order model are promising but do not alone prove this marked source comparison. Hold actual kinetic beta*kappa, all measured or arbitrary coincident contacts, and full E07.2.

## 4. Numerical exact-jet evaluation
The code below uses exact dual differential algebra but binary64 rounding and midpoint integration. At N=4, T/(C_A g²)=0.042144892663925224; at N=8, 0.034953229424501533. There are negative symmetrized near-soft samples at N=8 (minimum -0.41327), so this is not sign proof. At N=8 the three contribution arrays (mixedopen and covariance, before subtracting raw mixed F2) are: kappa0 [0.00378501, -0.01235226], F2=-0.012171642; kappa2 [-0.00454841, 0.01895041], F2=-0.016946834. No independent sign or factor review yet; these are diagnostic only.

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

def kin0(k):
 P,_,_=pm(k);return 2*Pp@P@Pm-1j*E('ni,ijk->njk',np.sin(k),gam)@Pm
def kin1(out,inp,n):
 t=(out[:,n]+inp[:,n])/2
 return 2*Pp@dP(out,inp,V(out,inp,n))@Pm-cb(np.cos(t))*gam[n]@Pm
def kin2BA(k,p,q,n,mu):
 out=k+p+q;inp=p+np.zeros_like(k)
 t=(out[:,n]+inp[:,n])/2
 k2=(.5j*cb(np.sin(t))*gam[n]@Pm if n==mu else 0)
 return 2*Pp@ddP_BA(k,p,q,n,mu)@Pm-k2
def keff1(k,p,n):
 out=k+p;inp=p+np.zeros_like(k);Pi,_,_=pm(inp);X=Pi@Pm
 return kin0(out)@ua(k,p,n)+kin1(out,inp,n)@X
def keff2(k,p,q,n,mu):
 out=k+p+q;mid=k+p;inp=p+np.zeros_like(k);Pi,_,_=pm(inp);X=Pi@Pm
 return kin0(out)@uab(k,p,q,n,mu)+kin1(out,mid,mu)@ua(k,p,n)+kin2BA(k,p,q,n,mu)@X
def clovmat(k,n):
 h=2*np.sin(k/2);c=np.cos(k/2);mat=J(np.zeros((npt,4,4),complex)) if isinstance(k,J) else np.zeros((npt,4,4),complex)
 for r,s in it.combinations(range(4),2):
  if n==s:mat=mat+1j*cb(c[:,r]*c[:,s]*h[:,r])*(gam[r]@gam[s])
  if n==r:mat=mat-1j*cb(c[:,r]*c[:,s]*h[:,s])*(gam[r]@gam[s])
 return mat
def fullab(kap,p,q,mu):
 G0=1/H0(k);T=J(np.zeros((npt,4,4),complex))
 for n in range(4):
  e=keff2(k,p,q,n,mu)
  Fgam=clovmat(-k,n)
  T+=cb(G0)*(Fgam@e)
 out=k+q;B=Kprime(k,q,mu);Gtot=G0/H0(out)
 C=J(np.zeros((npt,4,4),complex))
 for n in range(4):
  Fgam=sum(cb(B[:,a,n])*clovmat(out,a)for a in range(4))
  C+=cb(Gtot)*(Fgam@keff1(-k,p,n))
 target=(gam[1] if kap==0 else gam[0]@gam[1]@gam[2])@Pm
 return np.array([E('ij,nij->n',target.conj(),v).x[3]/2 for v in [T,C]])
tot=np.zeros(npt)
for kap in (0,2):
 p=J(np.zeros(4),p=np.eye(4)[kap]);acc=np.zeros((2,npt),complex)
 for rho,mu,sg in [(0,1,1),(1,0,-1)]:
  q=J(np.zeros(4),q=np.eye(4)[rho])
  acc+=sg*fullab(kap,p,q,mu)*(-.5)
 tot+=acc.real.sum(axis=0)
 # clover quadratic constant F01, hard raw momentum -k
 h=2*np.sin(k/2)
 aa=np.zeros((npt,4,4),complex)
 for n in (0,1):
  m=1-n
  qcoef=1j*h[:,n]*(6-h[:,m]**2)/16
  aa+=cb(qcoef/H0(k))*((gam[0]@gam[1])@(keff1(k,p,n).x[1]/1j))
 print(kap, acc.real.mean(axis=1),proj(aa,kap).mean())
 tot-=proj(aa,kap)
a=tot.reshape([N]*4)
sym=sum(a.transpose(p) for p in it.permutations(range(4)))/24
print("kinetic raw",a.min(),a.max(),np.mean(a), "sym",sym.min(),sym.max(),(sym<0).sum())

```
Signed /root/944_ward_math.
