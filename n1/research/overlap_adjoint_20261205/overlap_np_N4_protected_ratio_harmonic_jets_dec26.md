# N=4 nearest-time raw protected ratio: certified harmonic jets and scalar denominator

December 27, 2026. Fixed finite N=4 equal extents, all-axis AP adjoint half-overlap SU2, trivial center. Coordinates hμ=iσ·hμ^vec, constant fundamental links exp(hμ/N), centered field-order covariance −(D^-1−I)C^-1. Profiles x=0,y=e4 (u=−e4); normalized protected ratio R=−ΣAA/(4M)=1−F/(4M) where M=(M+M−+M−M+)/2. Use np-toron-protected-ratio-next-half-residue-dec27.md for residue notation; here compute only constant-link m=0 harmonic jets and denominator M2. Normal f10,f12 are NOT yet included, so no full next-half coefficient claimed. No continuum or κ inference.

## 1. Scalar denominator M0 and M2 exact intervals

On one-axis commuting constant holonomy hμ=θ n, neutral color unshifted and charged colors internal momentum shifts ±δ, δ=2θ/N, while Fourier phase stays the original AP p because constant links are translation invariant. In real adjoint basis with L antisymmetric unit color rotation on charged plane, expansion q^{ab}(θ)=δ_ab q0−iδ L_ab q'+δ² P_perp,ab q''/2. Therefore M0=3 det q0 and M quadratic coefficient in θ is (4/N²)[pol(q0,q'')−2det q'], with det polarization pol(A,B)=det(A+B)−det A−det B. This explicitly uses real color contraction, not squaring an unrelated complex root mode.

Centred symbol S(p)=i γ_ν sin pν/(R+W) C^-1, W=−1+Σ(1−cos p), R=sqrt(W²+Σsin²p), den=R+W. At u=−e4, momentum reflection gives q0=A t4, q'=i B_μ tμ, q''=C_μ t4, det tμ=+1. Put V=N⁴,

  A=V^-1 Σ_p sin²p4/den,
  B_μ=V^-1 Σ_p cos p4 (cos pμ/den−sin pμ den'_μ/den²),
  C_μ=V^-1 Σ_p sin p4 ∂_μ²(sin p4/den).

If μ≠4, derivative in last formula is sin p4[2(den')²/den³−den''/den²]; for μ=4 add −sin p4/den−2 cos p4 den'/den². Thus m_μμ=(8/N²)(A C_μ+B_μ²), m_avg=(3 m_spatial+m_time)/4.

Exact directed BigInt interval at scale10^32, AP sin/cos=±√2/2, 256 modes, all radical roots enclosed outward. Results (each displayed rounded center; exact intervals below):

  A≈0.0994048831807878628005027031226,
  M0≈0.0296439924005582451950768952784,
  B_s≈−0.00571948650555407246985653854878,
  B_t≈0.0781135040016408951308138916064,
  C_s≈0.0156947284819112924326751118925,
  C_t≈−0.1262929130571705057072052142625,
  m_s≈0.00079642258859289559759067783056,
  m_t≈−0.00322620638079753206629980446859,
  m_avg≈−0.00020923465375471131838194274422,
  m_avg/M0≈−0.007058248124188936348565308676.

Integer endpoints divided by 10^32:
A=[9940488318078786280050270312258,9940488318078786280050270312261];
M0=[2964399240055824519507689527842,2964399240055824519507689527845];
m_s=[79642258859289559759067783055,79642258859289559759067783057];
m_t=[−322620638079753206629980446860,−322620638079753206629980446858];
m_avg/M0=[−705824812418893634856530867606,−705824812418893634856530867503].

For checking analytic derivatives: K=W²+Σsin², K'=2 sin pμ(W+cos pμ), K''=2W cos pμ+2cos²pμ. R'=K'/(2R), R''=K''/(2R)−K'^2/(4R³), den'=R'+sin pμ, den''=R''+cos pμ. These formulas and exact radical intervals suffice to reproduce all scalar endpoints; the explicit BigInt script follows in §6.

## 2. Constant-link noncommuting response f4 and f6 (analytic Taylor, not finite differences)

For arbitrary constant h, use real adjoint generator L_μ=−2 cross(hμ)/N and Fourier shifts T_μ=e^{ipμ}exp(ε L_μ). In spin⊗color dimension12, expand A_W=B+iγ·S with B=−1+Σ[I−(T+T†)/2], S_μ=(T−T†)/(2i). Every coefficient T_μ^(n)=e^{ipμ}L_μ^n/n! and adjoint e^-ipμ (−L_μ)^n/n! is exact. At ε=0, H²=A_W†A_W=R²I scalar. Put T=H²/R²−I; its constant term zero. Through degree4 the exact functional calculus expansion is

 (H²)^−1/2=R^-1 Σ_{j=0}^4 binom(−1/2,j) T^j + O(ε^5),
 D=(I+A_W(H²)^−1/2)/2,
 K0=D(0)^−1=I−iγ·sin p/(R+W),
 K_n=−K0 Σ_{j=1}^n D_j K_{n−j}.

Fourier sum of −K_n C^-1 gives centered covariance coefficients for n>0; subtract I from K0 for centered constant. For each color a,b, mismatch B_n=q_n−r_n^T. Raw F4=2Σ det B2. Raw F6=2Σ[det B3+pol(B2,B4)] +Σ_μ (Aμ_singleton,3)^2; axial singleton linear term zero by global color, quadratic constant link zero by inversion, cubic term retained. This term is numerically nonzero for some rank-three color triples and omitting it changes w substantially.

Independent exact BigInt outward interval order2 Fourier check by a separate commutator-factorized spin 4×4 calculation: choose h in each pair of coordinate directions on two orthogonal unit color axes. All three spatial planes yield F4 in [4177043826762824306023445,4177043826762824306023448]/10^30; the three planes involving time enclosed [−1,1]/10^30 (zero to this certificate accuracy). Hypercubic permutation/axis-reflection average of the quartic scalar, already before O(4) averaging, gives u_raw e2, where e2=Σ cross²:

 u_raw ∈[2088521913381412153011721,2088521913381412153011725]/10^30.

Here u_raw=u/c00 in the residue memo because actual reduced amplitude includes vacuum density α etc. The color factor for pair h=e1,e2 is commutator [−i Lμ,−i Lν] with two nonzero real entries magnitude4/N²; this reproduces factor64/N⁴ times determinant of the spin mismatch coefficient.

## 3. Finite exact invariant projection of degree-six polynomial

The homogeneous degree6 raw F6 invariant under global SO3 color, under individual lattice axis sign flips (spatial reflections fix both sites; time reflection swaps separation and translation/interchange invariance restore sym source), and spatial permutations. Global h→−h plus SO3 row sign changes gives independent color-row signs. For any support of at most three distinct matrix entries in h (bipartite color rows/direction columns), its edges cannot form a cycle, so arbitrary sign choices are realized by these row/column flips. Hence F6 on such support already equals its even-monomial sign average. Each one-entry/rank-one constant h is flat, so its F6 zero.

To integrate the degree6 polynomial against iid real unit Gaussians in C×4 variables (C=2 or3 color rows, rest zero), only exponent patterns (6), (4,2), (2,2,2) survive. Singles zero; pair h entries set to1 gives sum of (4,2),(2,4) coefficients, each weighted by3; triple at1 minus its three pairs gives (2,2,2) coefficient. Therefore exact Gaussian expectation is Sum_triples F6 +(5−4C) Sum_pairs F6. Gram equivalence, including permutations of spatial columns, reduces these supports to only 13 non-rank-one classes; rank tests integer minors, no numeric rank ambiguity. Rank2 has 12 pairs and48 triples in six triple classes, rank3 has36 pairs and204 triples in eleven triple classes.

O4 column average must be v_raw e1e2+w_raw e3, with rank1 vanishing eliminating e1³. E[e2]=12 choose(C,2) by squared 2×2 minors, and radial Gaussian moment E[e1e2]=(4C+4)E[e2]. Thus rank2 E=144 v_raw; rank3 E=576 v_raw+24 w_raw (E[e3]=choose(4,3)×3!=24 by Cauchy-Binet). This proves exact finite invariant extraction without stochastic orientations.

Analytic Taylor double and clongdouble independent evaluations agree within 4e−20 absolute on the final v,w (matrix inverse Taylor residual ≤5.5e−20 clongdouble). The 13-class values are archived by the script below. The binary64 componentwise complex-ball propagation gives certified L1 complex radii with standard IEEE operation error bounds:

  v_raw=2.5070062731481535e−7 ±7.121169115724964e−16,
  w_raw=2.5250499771988734e−5 ±4.360626273838761e−14.

The propagated intervals include the tiny computed imaginary parts. More conservative real intervals used in final sign propagation: v_raw∈[2.50700626,2.50700629]×10^-7; w_raw∈[2.52504997,2.52504999]×10^-5. The fixed source is real by finite polynomial/orientation symmetry, but complex magnitude error is retained.

## 4. Actual harmonic half-coefficient partial result

Reduced vacuum density c0Z=c00+αe1. Hence actual f4 coefficient u=c00 u_raw and f6 invariant coefficients v=c00[v_raw+(α/c00)u_raw], w=c00 w_raw. On equal extents P6 is hypercubic invariant. Average f4 under discrete axis sign/permutation group (sufficient to make degree4 scalar u e2) before O4 angular integration against P6. Thus overline(f4 P6)=u overline(e2 P6), giving x=−2u c/(9N²), y=u c/(3N²), z=0 exactly in residue memo. The additional angular deficit K drops out for this actual observable.

N4 vacuum Δ4 interval exact:
[−53653550123745012173387435914883,−53653550123745012173387435911287]/10^32,
so α/c00≈−0.15496720864269586. The known vacuum coefficient formula gives a1Z/b0Z≈0.38683744628 and denominator M2 adds known a1M/b0M≈0.41337605276. Using only m=0 harmonic jets,

 X/c00=−(7/2)D [v_raw+(α/c00)u_raw+u_raw/N²]
           +(7/2)J [w_raw−3u_raw/(2N²)],
 a3_m0/b0M =4 c^−3/2 X/(c00 M0),
 b2_harmonic/b0M=3u_raw/(c M0).

Certified combined intervals, propagating the broad v,w intervals, exact u,M0,m_avg/M0, exact Δ4 and π∈[3.14159,3.14160]:

 a3_m0/b0M ∈[0.00025204003237585247,0.0002520404769726793],
 b2_harmonic/b0M≈0.00010568019407578592,
 H_harmonic=a3_m0/b0M−(b2_harmonic/b0M)(a1M/b0M)
       ∈[0.00020835431981617214,0.00020835483394086273]>0.

Raw R half sign carries −1/4. This is the constant-link harmonic part PLUS its corresponding scalar denominator subtraction, **not the full normalized coefficient**. The normal Gaussian contribution f10,f12 could cancel or overwhelm it. No claim of actual next half sign until normal source derivative terms are evaluated.

## 5. Tractable normal continuation (not yet computed here)

To obtain averaged f12, evaluate c1F(h) along each one-axis commuting constant h. Bcall(h,0)=0 exactly at these flat links, so c1F/c0Z is purely the Gaussian normal linear response contraction; second derivative source and normal coordinate nonlinearities are absent. The linear Bcall response annihilates gauge directions at flats (covariant Bcall transforms zero to zero); hence use full Feynman-gauge left-Maurer covariance 1/hat k_color² on p≠0 periodic transfers, with retained harmonic zero momentum excluded. The exact Frechet divided difference at commuting flat Fourier p,q is
 δ(H²)^−1/2_{pq}=−δ(H²)_{pq}/[R_p R_q(R_p+R_q)],
 δD=1/2[δA/R_q+A_p δroot], δK=−K_p δD K_q;
 left-link color perturbation δA_{pq,ab}=T_ab/2[−(1−γμ)e^{i(qμ+θ_b)}+(1+γμ)e^{−i(pμ+θ_a)}].
Then contract Fourier response over actual periodic k≠0, color and µ with common covariance; use half second derivative along one-axis h and spatial/time average for f12. This is a concrete finite calculation, not additional continuum estimate. It is outside completed harmonic certificate.

## 6. Reproducible componentwise interval Python Taylor/averaging script

Run with NumPy, IEEE round-to-nearest, explicit sequential center dot multiplication and componentwise complex L1 radii. Each real/imag scalar multiplication/addition bounded by conservative gamma(k)=ku/(1−ku), gamma(8n) for a complex n-term dot. Radius products nonnegative, inflated by gamma(4n) and outward nextafter guard; guard additional128u covers scalar bound-expression rounding. No overflow; tiny positive guard prevents vanishing radii. Binary64 run gave the certified bounds quoted above; longdouble replay optional. Rank grouping uses exact integer minors and spatial-permutation Gram keys. No files or external code needed.

```python
import numpy as np,itertools,math
from collections import Counter
rt=np.float64; ct=np.complex128; u=np.finfo(rt).eps/2
def guard(x):return np.nextafter(np.asarray(x,dtype=rt)*(1+128*u)+np.float64('1e-300'),np.float64('inf'))
def gamma(k):return rt(k)*u/(1-rt(k)*u)
class Ball:
 def __init__(self,m,e=0):
  self.m=np.asarray(m,dtype=ct);self.e=np.broadcast_to(np.asarray(e,dtype=rt),self.m.shape)
  self.a=guard(np.abs(self.m.real)+np.abs(self.m.imag))
 def __add__(self,b):
  b=B(b);return Ball(self.m+b.m,guard(self.e+b.e+gamma(2)*(self.a+b.a)))
 __radd__=__add__
 def __neg__(self):return Ball(-self.m,self.e)
 def __sub__(self,b):return self+-B(b)
 def __rsub__(self,b):return B(b)+-self
 def __mul__(self,b):
  b=B(b);return Ball(self.m*b.m,guard(self.a*b.e+self.e*b.a+self.e*b.e+gamma(6)*self.a*b.a))
 __rmul__=__mul__
 def __matmul__(self,b):
  b=B(b);n=self.m.shape[-1]
  c=self.m[..., :,0,None]*b.m[...,0,None,:]
  for k in range(1,n):c=c+self.m[..., :,k,None]*b.m[...,k,None,:]
  # nonnegative matrix products, explicitly bounded rounded sums
  e=self.a@b.e+self.e@b.a+self.e@b.e+gamma(8*n)*(self.a@b.a)
  return Ball(c,guard(e*(1+gamma(4*n))))
 def cj(self):return Ball(self.m.conj(),self.e)
 def trans(self,*axes):return Ball(self.m.transpose(*axes),self.e.transpose(*axes))
 def reshape(self,*sh):return Ball(self.m.reshape(*sh),self.e.reshape(*sh))
 def __getitem__(self,i):return Ball(self.m[i],self.e[i])
 def sum(self,axis=None):
  n=self.m.size if axis is None else self.m.shape[axis]
  return Ball(self.m.sum(axis=axis),guard((self.e.sum(axis=axis)+gamma(2*n)*self.a.sum(axis=axis))*(1+gamma(2*n))))
 def recip(self):
  assert np.max(np.abs(self.m.imag))==0
  l=np.nextafter(np.abs(self.m.real)-self.e,-np.float64('inf'));assert np.min(l)>0
  return Ball(1/self.m.real,guard(self.e/(l*l)+gamma(3)/l))
 def sqrt(self):
  assert np.max(np.abs(self.m.imag))==0
  l=np.nextafter(self.m.real-self.e,-np.float64('inf'));assert np.min(l)>0
  return Ball(np.sqrt(self.m.real),guard(self.e/(2*np.sqrt(l))+gamma(3)*np.sqrt(self.a+self.e)))
 def __truediv__(self,b):return self*B(b).recip()
 def __pow__(self,n):
  if n<0:return self.recip()**(-n)
  r=B(1)
  for i in range(n):r=r*self
  return r
def B(a):return a if isinstance(a,Ball) else Ball(a)
def kron(a,b):
 a,b=B(a),B(b);return Ball(np.kron(a.m,b.m),guard(np.kron(a.a,b.e)+np.kron(a.e,b.a)+np.kron(a.e,b.e)+gamma(6)*np.kron(a.a,b.a)))
N=4;V=N**4
q=Ball(np.sqrt(rt(.5)),2*u);ss0=[q,q,-q,-q];cs0=[q,-q,-q,q]
ks=np.array(list(itertools.product(range(N),repeat=4)))
ss=Ball(np.array([v.m for v in ss0])[ks],q.e);cc=Ball(np.array([v.m for v in cs0])[ks],q.e)
W=-1+(1-cc).sum(axis=1);R=(W**2+(ss**2).sum(axis=1)).sqrt();phase=cc[:,3]-1j*ss[:,3]
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]],complex),np.array([[1,0],[0,-1]],complex)]
G=[np.block([[np.zeros((2,2)),-1j*s],[1j*s,np.zeros((2,2))]]) for s in sig]
G.append(np.block([[np.zeros((2,2)),np.eye(2)],[np.eye(2),np.zeros((2,2))]]))
J=np.array([[0,1],[-1,0]]);C=np.block([[-J,np.zeros((2,2))],[np.zeros((2,2)),J]]);Ci=-C;G5=np.diag([1,1,-1,-1]);BA=[B(C@g@G5) for g in G]
gc=[B(np.kron(g,np.eye(3))) for g in G];ci=B(np.kron(Ci,np.eye(3)));I=B(np.broadcast_to(np.eye(12,dtype=complex),(V,12,12)));Z=B(np.zeros_like(I.m))
VS=sum((ss[:,i,None,None]*gc[i] for i in range(4)),Z)
A0=W[:,None,None]*I+1j*VS;K0=I-1j*VS/(R+W)[:,None,None]
def pm(a,b):return [sum((a[j]@b[k-j] for j in range(k+1)),Z) for k in range(5)]
def cross(v):return np.array([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]])
def one(h):
 AW=[A0]+[Z for i in range(4)]
 for mu in range(4):
  L=B(-.5*cross(h[:,mu]));P=B(np.eye(3))
  for k in range(1,5):
   P=(P@L)/k
   if k%2:bm=-1j*ss[:,mu];sm=-1j*cc[:,mu]
   else:bm=-cc[:,mu];sm=ss[:,mu]
   AW[k]=AW[k]+bm[:,None,None]*kron(np.eye(4),P)+1j*sm[:,None,None]*kron(G[mu],P)
 H2=pm([a.cj().trans(0,2,1) for a in AW],AW)
 Rb=R[:,None,None]
 T=[Z]+[H2[k]/Rb**2 for k in range(1,5)]
 power=[I]+[Z for i in range(4)]
 inv=[I/Rb]+[Z for i in range(4)];coeff=B(1)
 for m in range(1,5):
  power=pm(power,T);coeff=coeff*(-.5-(m-1))/m
  for k in range(m,5):inv[k]=inv[k]+coeff*power[k]/Rb
 DD=[a/2 for a in pm(AW,inv)]
 KK=[K0]
 for k in range(1,5):
  KK.append(-K0@sum((DD[j]@KK[k-j] for j in range(1,k+1)),Z))
 Sm=[-k@ci for k in KK];Sm[0]=-(KK[0]-I)@ci
 SU=[(phase[:,None,None]*s).sum(axis=0)/V for s in Sm];SZ=[s.sum(axis=0)/V for s in Sm]
 def mismatch(S):
  S=S.reshape(4,3,4,3).trans(1,3,0,2)
  return S[:,:,:2,2:]-S[:,:,2:,:2].trans(0,1,3,2)
 B2,B3,B4=map(mismatch,SU[2:])
 def det(X):return X[...,0,0]*X[...,1,1]-X[...,0,1]*X[...,1,0]
 def pol(A,B):return A[...,0,0]*B[...,1,1]+B[...,0,0]*A[...,1,1]-A[...,0,1]*B[...,1,0]-B[...,0,1]*A[...,1,0]
 SZ3=SZ[3].reshape(4,3,4,3)
 trace=sum((SZ3[:,a,:,a] for a in range(3)),B(np.zeros((4,4))))
 A3=[(b*trace).sum()/2 for b in BA]
 F4=2*det(B2).sum();F6=2*(pol(B2,B4)+det(B3)).sum()+sum(a*a for a in A3)
 return F4,F6,[np.max(B2.e),np.max(B3.e),np.max(B4.e)]
perms=list(itertools.permutations(range(3)))
def key(h):
 g=h.T@h
 return min(tuple(g[np.ix_(list(p)+[3],list(p)+[3])].ravel()) for p in perms)
def rank1(h):return all(h[a,i]*h[b,j]==h[a,j]*h[b,i] for a,b in itertools.combinations(range(3),2) for i,j in itertools.combinations(range(4),2))
allh={};groups={}
for Cn in [2,3]:
 for k in [2,3]:
  ccnt=Counter()
  for inds in itertools.combinations(range(Cn*4),k):
   h=np.zeros((3,4),int)
   for i in inds:h[i//4,i%4]=1
   if rank1(h):continue
   ky=key(h);ccnt[ky]+=1;allh[ky]=h
  groups[Cn,k]=ccnt
vals={}
for i,(ky,h) in enumerate(allh.items()):
 F4,F6,e=one(h);vals[ky]=F6
 print(i,F4.m,F4.e,F6.m,F6.e,e,flush=True)
def ex(Cn):return sum(groups[Cn,3][k]*vals[k] for k in groups[Cn,3])+(5-4*Cn)*sum(groups[Cn,2][k]*vals[k] for k in groups[Cn,2])
v=ex(2)/144;w=(ex(3)-576*v)/24
print('BOUNDS',v.m,v.e,w.m,w.e,flush=True)

```

## 7. Exact scalar M2 interval replay (JavaScript BigInt, no floating arithmetic)

```javascript
const L=10n**32n;
const fl=(a,b)=>{if(b<0n){a=-a;b=-b}let q=a/b;return a<0n&&a%b!==0n?q-1n:q},ce=(a,b)=>-fl(-a,b),I=n=>[BigInt(n)*L,BigInt(n)*L],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(c.reduce((x,y)=>x<y?x:y),L),ce(c.reduce((x,y)=>x>y?x:y),L)]};
const div=(a,b)=>{if(b[0]<=0n&&b[1]>=0n)throw Error("zero");let q=[],u=[];for(let x of a)for(let y of b){q.push(fl(x*L,y));u.push(ce(x*L,y))}return [q.reduce((x,y)=>x<y?x:y),u.reduce((x,y)=>x>y?x:y)]};
const sq=a=>{let a0=a[0]*a[0],a1=a[1]*a[1],m=a[0]<=0n&&a[1]>=0n?0n:a0<a1?a0:a1,M=a0>a1?a0:a1;return [fl(m,L),ce(M,L)]};
function isq(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const sqrt=a=>{if(a[0]<0n)throw Error("negative sqrt");let l=isq(a[0]*L),u=isq(a[1]*L);return [l,u*u===a[1]*L?u:u+1n]};
let q=div(sqrt(I(2)),I(2)),sn=[q,q,neg(q),neg(q)],cs=[q,neg(q),neg(q),q];
let A=I(0),B=Array.from({length:4},()=>I(0)),C=Array.from({length:4},()=>I(0)),N=4,V=N**4;
for(let a=0;a<N;a++)for(let b=0;b<N;b++)for(let c=0;c<N;c++)for(let d=0;d<N;d++){
 let ss=[a,b,c,d].map(k=>sn[k]),cc=[a,b,c,d].map(k=>cs[k]),W=I(-1),sin2=I(0);
 for(let j=0;j<4;j++){W=add(W,sub(I(1),cc[j]));sin2=add(sin2,sq(ss[j]))}
 let R=sqrt(add(sq(W),sin2)),D=add(R,W),D2=sq(D),D3=mul(D,D2);A=add(A,div(sq(ss[3]),D));
 for(let j=0;j<4;j++){
  let K1=mul(I(2),mul(ss[j],add(W,cc[j]))),K2=mul(I(2),add(mul(W,cc[j]),sq(cc[j]))),
      R1=div(K1,mul(I(2),R)),R2=sub(div(K2,mul(I(2),R)),div(sq(K1),mul(I(4),mul(sq(R),R)))),
      D1=add(R1,ss[j]),DD2=add(R2,cc[j]);
  B[j]=add(B[j],mul(cc[3],sub(div(cc[j],D),div(mul(ss[j],D1),D2))));
  let second=mul(ss[3],sub(div(mul(I(2),sq(D1)),D3),div(DD2,D2)));
  if(j===3)second=sub(sub(second,div(ss[3],D)),div(mul(I(2),mul(cc[3],D1)),D2));
  C[j]=add(C[j],mul(ss[3],second));
 }
}
A=div(A,I(V));B=B.map(x=>div(x,I(V)));C=C.map(x=>div(x,I(V)));
let M0=mul(I(3),sq(A)),m=B.map((b,j)=>div(mul(I(8),add(mul(A,C[j]),sq(b))),I(N*N))),avg=div(m.reduce(add,I(0)),I(4));
console.log({scale:L.toString(),A:A.map(String),B:B.map(x=>x.map(String)),C:C.map(x=>x.map(String)),M0:M0.map(String),m:m.map(x=>x.map(String)),avg:avg.map(String),ratio:div(avg,M0).map(String)});
```

The vacuum Δ4 uses the same interval W,R,den and derivatives; add Σ_AP[(R''+c1)/(R+W)−((R'+s1)/(R+W))²−R''/R+(R'/R)²] and subtract periodic nonzero sum 2 cos p1/Lp−4 sin²p1/Lp² with periodic sin/cos exactly integers and Lp=2Σ(1−cos p). The exact endpoints in §4 follow. Combining interval source coefficients, M0 and ratio with the stated rational π enclosure is sufficient to certify the displayed harmonic partial sign. No probabilistic error estimate is used.
