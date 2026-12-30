# Certified full next half-power of raw nearest-time protected Fierz ratio, N=4

December 27, 2026. Research-only. Fixed finite 4^4 equal extents, all-axis AP adjoint SU2 half-overlap, trivial center, smooth collar, positive actual massless Pf law. Raw centered field-order covariance S=−(D^-1−I)C^-1 and fixed β-independent nearest-time separated x=0,y=e4. M=(M+M−+M−M+)/2, F=Σ A_μ(x) A_μ(y)+4M in same-bare-normalization centered polynomial. R=−Σ⟨AA⟩/(4⟨M⟩)=1−I_F/(4 I_M). Inputs np-N4-protected-ratio-harmonic-jets-dec27.md for certified harmonic+denominator coefficients; np-toron-protected-ratio-next-half-residue-dec27.md for residue and quotient formula; local toron Mellin theorem. This now computes the complete normal contribution to the next half coefficient. No continuum, physical κ, or score claim.

**Result.** With p=(9V−3)/2, L=logβ and exact Mellin coefficients
 I_F=β^-p−1[b2^F L+a2^F+a3^F β^-1/2+…],
 I_M=β^-p[b0^M L+a0^M+a1^M β^-1/2+…],
the fixed-volume normalized protected ratio obeys

 lim_{β→∞} β^{3/2} L [ R − {1−(b2^F L+a2^F)/(4β(b0^M L+a0^M))} ]
       ∈ [0.0007735667591275583, 0.0007735682017309218].       (1)

This rigorous positive interval is after subtracting the **entire exact leading rational logarithmic term** (not only its β^-1 leading constant). Equivalently the half coefficient of I_F/I_M is enclosed by [−0.003094272806923687,−0.003094267036510233]. Both normal and harmonic parts included; normal dominates with opposite sign. Coefficients a2^F and a0^M need not be numerically evaluated to certify (1): existence and exact role in subtraction follows from the Mellin theorem. This is a nonzero odd bare-g power g³/log(1/g) in a specific ratio of two local centered source correlations at fixed regulator, not a physical continuum SUSY transformation.

## 1. Normal Gaussian jets require only first source response on commuting flat backgrounds

Use central log-Coulomb chart h constant mean and zero-mean divergence-free normal coordinates. The exact reduced action is constant-link Wilson action (z_*(h)=0), and the normal Morse coordinates y have action |y|². At any commuting flat constant h, centered spin mismatch B=q−r^T and axial singleton means vanish exactly. Hence for the raw Fierz discrepancy, quadratic in those response objects, its first normal Gaussian coefficient divided by vacuum leading density c0Z(h) is

 G(h)= E of the quadratic discrepancy of the linear source response under scaled normal Gaussian.

In original left-Maurer link coordinates the flat Hessian is d_A†d_A, with action (1/2)⟨z,H z⟩. For each nonzero lattice momentum transfer k and complex adjoint color weight c, covariant forward difference has v_µ=1−exp i(kµ+θ_{cµ}), θ_cµ=2 w_c hµ/N along a commuting Cartan background. Normal covariance on v⊥ is 1/hat k_c², hat k_c²=Σ|vµ|². Linear discrepancy response vanishes in gauge direction v: differentiating a gauge transformation of B(flat)=0 preserves zero. Thus one may use full Feynman-gauge covariance δ_µν/hat k_c² instead of the transverse projection, without adding gauge contamination. Nonzero k only: constant modes h retained for toron integration. The zero-mean log normal slice maps to zero-mean left-Maurer variations at constant links; based-gauge constant compensation lies in retained harmonic block and is irrelevant to this contraction. This is the same direct Gaussian quotient argument used in the vacuum density computation.

Parameterizing commuting one-axis h_λ=θ n in color Cartan direction, G(h)=G0+θ² G2_λ+… (linear part cancels). Its O4 quadratic average uses G2avg=(3G2_s+G2_t)/4. Since c1F(h)=c0Z(h)G(h) at these flats, and the quadratic invariant projection needs only one-axis derivatives,

  f10/c00=G0,   d/c00=G2avg+(α/c00)G0.

This avoids needing the general higher normal Morse derivative: restricting to commuting h makes B(h,0)=0, and the desired invariant quadratic trace is accessible on these four axes. Exact normal contribution to the normalized half coefficient from the previous residue formula then simplifies:

 H_normal = −4D/(sqrt(c) M0) [G2avg−G0 m_avg/M0],       (2)

with D=3√π/4, c=2. Derivation: a3_m1/b0M=−4/(sqrt c M0)[(G2avg+(α/c00+7/(9N²))G0)D+7G0 J/(6N²)]; b2_normal/b0M=G0/M0. Subtract its denominator correction (G0/M0)(a1M/b0M), where a1M/b0M=a1Z/b0Z−4D m_avg/(sqrt c M0), and the exact vacuum α,J terms cancel. Thus no unknown vacuum derivative remains in (2).

## 2. Exact momentum-pair response and scalar axial reduction

Use complex adjoint color basis (+,0,−) with e_+=(e1+i e2)/sqrt2, e0=e3,e_-=bar e+, weights w=(1,0,−1). For h=iσ·θe3 constant, internal shifts θ_aµ=2θw_a/N in background direction, others zero. Use raw AP fermion momenta q, periodic nonzero gluon k, p=q+k mod 2π, and color transition outgoing a/incoming b. A complex Fourier gluon mode c has generator T^c=eigenbasis ad(iσ·e_c) matrix, exact nonzero entries T=i t:
 c=+: (a,b,t)=(+,0,−2),(0,−,+2);
 c=0: (+,+,+2),(−,−,−2);
 c=−: (0,+,−2),(−,0,+2).
This follows directly from ad(iσ·v)u=−2 v×u, and eigenbasis convention above. Reality pairs (k,c) with (−k,−c); finite Gaussian covariance of unnormalized mode amplitudes e^{ikx} is 1/(V hat k_c²).

For each color momentum `l`, W_l=−1+Σ(1−cos l), R_l=sqrt(W_l²+Σsin²l), u_l,ν=sin l_ν/(R_l+W_l), U_l=γ·u_l, K_l=D_l^-1=I−iU_l and Kbar_l=I+iU_l. Let A_l=W_l+iγ sin l. For left-Maurer perturbation on direction μ, write internally shifted q_b=q+θ_b,p_a=p+θ_a. The exact Wilson matrix variation per T_ab is

 δA = a I+b γμ,      δA† = a I−bγμ,
 a=(e^{-ip_aµ}−e^{iq_bµ})/2, b=(e^{-ip_aµ}+e^{iq_bµ})/2.

The dagger here is the complexified variation of A†, not conjugate of the same k-block, derived by differentiating its backward/forward nearest-link shifts. Gauge-direction check: multiply each direction by v_µ=1−exp i(kµ+θ_cµ). Selection w_a=w_b+w_c gives δA(v)=A_q−A_p (times T_ab), i.e. exact infinitesimal gauge conjugation. Likewise for D and K; covariance variation then difference of flat pure-vector spin covariances, whose mismatch is zero.

For generic mode, exact divided difference
 δ(H²)^−1/2_{pq}=−δ(H²)_{pq}/(R_p R_q(R_p+R_q)),
 δ(H²)=A_p†δA+δA† A_q,
 δD=1/2[δA/R_q+A_p δroot],
 δS=K_p δD K_q C^-1.

Using A_p A_p†=R_p² and K_p A_p/R_p=Kbar_p yields the exact simplification

 δS/T_ab = [K_p(aI+bγμ)K_q−Kbar_p(aI−bγμ)Kbar_q] C^-1/[2(R_p+R_q)]
          = [−i a(U_p+U_q)+b(γμ−U_p γμ U_q)] C^-1/(R_p+R_q).

All spin-vector terms cancel from q−r^T and axial singleton. Only triple products with distinct gamma labels remain. For each pair ν<ρ, ν,ρ≠μ, the corresponding axial Clifford coefficient, up to a constant orientation sign irrelevant to norms and same-component coherent color sum, is

 C_{νρ}(p,q;a,b,μ)=− b/(R_p+R_q) [u_{pν}u_{qρ}−u_{pρ}u_{qν}].
 
This is a scalar expression, no matrix inverse beyond the stated scalar denominators. Its three complementary gamma-triple matrices are orthogonal in spin Frobenius inner product; after multiplication by C^-1 they are spin antisymmetric. Thus mismatch q−r^T=2 upper-right block and each upper-right Frobenius norm²=2, giving spin mismatch squared norm 8 Σ |axial coefficient|². For singleton A_σ=(1/2)X^TCγσγ5X, contraction with γτγ5 C^-1 gives (1/2)tr[(Cγσγ5)^T γτγ5 C^-1]=2δστ, so singleton squares have factor4, same signs per corresponding component.

## 3. Color contraction and absolute normalized Gaussian response

At real gauge fields the centered covariance obeys quaternionic spin reality S Jspin=Jspin bar S. For complex mode (k,c), conjugate mode (−k,−c) in the root basis (color metric pairs opposite weights) gives mismatch partner B_{−a,−b}(−k,−c)=J^-1 bar B_ab(k,c) J. Determinant polarization pol(B,J^-1 bar B J)=Σ_{i,j}|B_ij|² exactly. Indeed J^-1 bar B J is adjugate of B†. The raw cross Fierz discrepancy is 2Σ det B; in its quadratic Gaussian average the factor2 cancels the polarization factor1/2, and pairing modes gives sum of these Frobenius norms. Color basis W=(e+,e0,e−) transforms a spin covariance operator by W†…W; invariant real-color quadratic sum pairs new entries (a,b) with (−a,−b), not two equal charged indices. This verifies using |T_ab|² in the cross sum. For singletons color trace allows c=0 only, coherent summation over a=b before square. Translation invariance of constant links gives relative factor e^{ik·(x−y)}=e^-ik4 in singleton products; sum conjugate modes gives cos k4.

Define for each color transition and μ,pair νρ the spin axial amplitude
  z_xy = (T_ab/V) Σ_q e^{−i q4} C_{νρ}(q+k,q;a,b,μ),
  z_0  = (T_ab/V) Σ_q C_{νρ}(q+k,q;a,b,μ).
The external Fourier phase is unshifted AP q, while internal color momentum shifts are inside C; this is the fixed constant-link gauge. Then the actual raw normal Gaussian coefficient is

 G(h)=(1/V) Σ_{k≠0,c,μ} 1/hat k_c² [
     8 Σ_{a,b,ν<ρ;νρ≠μ} |z_xy|²
     +4 cos k4 Σ_{ν<ρ;νρ≠μ} |Σ_{a=b} z_0|² ].

This formula includes periodic nonzero transfer momenta 255, all three gauge colors, four directions, all AP fermion p and the actual left-Maurer Lie basis. The external Fourier and normal mode covariance each use the required 1/V; no h-dependent gauge volume factor enters because the normalized Gaussian contraction is within c1F/c0Z. The trace singleton term vanishes at h=0 by color, but generally contributes to its θ² coefficient and is retained.

## 4. Independent checks and certified scalar intervals

Three independent implementations/checks agree:

* Earlier check_overlap_np_neutral_separable_FFT_dec26.py fixed N4 perturbation FFT, using explicit transverse gauge covariance and first sign derivative: reality error5.96e−18, transverse error7.31e−18, G0=6.334372871103138e−5; harmonic 3u/c=3.132782870072113e−6, sum6.64765115811035e−5. This agrees with both actual Gaussian normal normalization and previously certified constant harmonic.
* Independent full-spin 4×4 divided-difference momentum-pair analytic θ Taylor, without axial reduction, reproduces scalar G0 and both θ² values. Archived separately below if needed; it includes spin mismatch and trace singleton directly.
* Scalar axial formula above, double and clongdouble, reproduce θ² to <2e−19 absolute. Then actual real outward interval arithmetic on all scalar jets certifies each term of full sum.

Scalar interval results (binary64 outward nextafter of every primitive operation; pairwise outward sums, exact radicals sin/cos π/4, analytic Taylor coefficients rather than finite differences):

 G0∈[6.334372871101981e−5, 6.334372871104267e−5],
 G2_s cross∈[3.241585198113961e−5,3.241585198116050e−5],
 G2_s axial∈[2.696160280782629e−6,2.696160280783470e−6],
 G2_s total∈[3.511201226192223e−5,3.5112012261943975e−5],
 G2_t cross∈[−9.837562951634704e−6,−9.837562951622285e−6],
 G2_t axial∈[6.866801104541154e−6,6.866801104543025e−6],
 G2_t total∈[−2.9707618470935507e−6,−2.9707618470792596e−6].

Linear θ coefficients enclose zero within ±7e−18, as exact symmetry requires. The time singleton contribution is substantial; omission would be incorrect. The clongdouble centers are G0=6.3343728711031361294e−5, G2_s=3.5112012261933134186e−5, G2_t=−2.970761847086394861e−6.

Combine these with H_harmonic from the independent certified harmonic memo, exact M0 and m_avg/M0 intervals, D=3√π/4, c=2. Use deliberately wider rational outward bounds (all at scale10^32 below). With π∈[3.14159,3.14160] and prior harmonic propagation, G2_avg∈[0.00002559131873466826,0.00002559131873468819], G2_avg−G0 m_avg/M0∈[0.000026038414489021946,0.000026038414489042034]. Equation (2) normal H∈[−0.0033026271267398593,−0.003302621870451096]. Add harmonic H_h∈[0.00020835431981617214,0.00020835483394086273], yielding complete H negative interval stated above; raw R sign and factor −1/4 give (1). No unseen normal coefficient is left in this particular half-residue combination.

The leading β^-1 coefficient b2^F/b0M is also nonzero: (G0+3u_raw/c)/M0≈6.64765115811e−5/0.02964399240056≈0.00224 (R leading decrement divided by4). Its inverse-log terms are precisely why one must subtract the full leading rational logarithm for the claimed half limit.

## 5. Reproducible outward scalar interval calculation

The following is the actual executed Python/NumPy interval code. Only real arithmetic with IEEE round-to-nearest followed by nextafter outwards; no matrix BLAS assumed. Jet lists [constant, first, second Taylor coefficient] use convolution, exact binary rational θ shifts ±1/2, AP radicals enclosed through outward sqrt. All interval denominators tested away from zero. Pairwise sums are explicit outward interval sums. No source file dependence, random sampling, or finite difference. Runtime on cloud about50s spatial and40s time.

```python
import numpy as np,itertools,time
N=4;V=N**4
ks=np.array(list(itertools.product(range(N),repeat=4)),int);klist=ks[1:]
pidx=((klist[:,None,:]+ks[None,:,:])%N)@np.array([N**3,N**2,N,1])
weights=[1,0,-1]
# Color generators T=i*t in charge basis (+,0,-)
trans=[[(0,1,-2),(1,2,2)],[(0,0,2),(2,2,-2)],[(1,0,-2),(2,1,2)]]
lo=lambda x:np.nextafter(x,-np.inf)
hi=lambda x:np.nextafter(x,np.inf)
def I(x):x=np.asarray(x,dtype=np.float64);return (x,x)
def add(a,b):return (lo(a[0]+b[0]),hi(a[1]+b[1]))
def neg(a):return(-a[1],-a[0])
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 p=np.stack(np.broadcast_arrays(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]))
 return(lo(np.min(p,axis=0)),hi(np.max(p,axis=0)))
def inv(a):
 assert not np.any((a[0]<=0)&(a[1]>=0))
 return(lo(1/a[1]),hi(1/a[0]))
def sqrt(a):
 assert np.all(a[0]>=0)
 return(lo(np.sqrt(a[0])),hi(np.sqrt(a[1])))
def ix(a,i):return(a[0][i],a[1][i])
def rsum(a,axis):
 # Explicit outward interval pairwise real sums; no BLAS or reduction assumption.
 x=np.moveaxis(a[0],axis,-1);y=np.moveaxis(a[1],axis,-1)
 while x.shape[-1]>1:
  n=x.shape[-1];k=n//2
  X=lo(x[...,:2*k:2]+x[...,1:2*k:2]);Y=hi(y[...,:2*k:2]+y[...,1:2*k:2])
  if n%2:X=np.concatenate([X,x[...,-1:]],axis=-1);Y=np.concatenate([Y,y[...,-1:]],axis=-1)
  x,y=X,Y
 return(x[...,0],y[...,0])
def js(a,b):return [add(a[j],b[j]) for j in range(3)]
def jneg(a):return [neg(v) for v in a]
def jd(a,b):return js(a,jneg(b))
def jm(a,b):return [mul(a[0],b[0]),add(mul(a[0],b[1]),mul(a[1],b[0])),add(add(mul(a[0],b[2]),mul(a[1],b[1])),mul(a[2],b[0]))]
def scale(a,s):return [mul(x,I(s)) for x in a]
def ji(a):
 R=inv(a[0]);R2=mul(R,R);R3=mul(R2,R)
 return[R,neg(mul(a[1],R2)),sub(mul(mul(a[1],a[1]),R3),mul(a[2],R2))]
def jr(a):
 r0=sqrt(a[0]);r1=mul(a[1],inv(mul(I(2),r0)));r2=mul(sub(a[2],mul(r1,r1)),inv(mul(I(2),r0)))
 return[r0,r1,r2]
def jix(a,i):return[ix(x,i) for x in a]
def jrsum(a,axis):return[rsum(x,axis) for x in a]
def zero(shape):return[I(np.zeros(shape)) for _ in range(3)]
def norm2(re,im):return js(jm(re,re),jm(im,im))
def data(axis,w,AP=True):
 q=mul(sqrt(I(2)),I(.5));nq=neg(q);Z=I(0);P=I(1);M=I(-1)
 ss0=[q,q,nq,nq] if AP else[Z,P,Z,M]
 cc0=[q,nq,nq,q] if AP else[P,Z,M,Z]
 kk=ks if AP else klist
 sb=(np.array([v[0] for v in ss0])[kk],np.array([v[1] for v in ss0])[kk])
 cb=(np.array([v[0] for v in cc0])[kk],np.array([v[1] for v in cc0])[kk])
 lam=np.zeros(4);lam[axis]=w/2
 ss=[sb,mul(cb,I(lam)),mul(sb,I(-lam*lam/2))]
 cc=[cb,mul(sb,I(-lam)),mul(cb,I(-lam*lam/2))]
 if not AP:
  L=scale(jrsum(cc,-1),-2);L[0]=add(L[0],I(8));return ji(L)
 W=jneg(jrsum(cc,-1));W[0]=add(W[0],I(3))
 R=jr(js(jm(W,W),jrsum(jm(ss,ss),-1)))
 den=jix(ji(js(R,W)),(slice(None),None));U=jm(ss,den)
 return U,R,cc,ss
def run(axis,bs=16):
 flat=[data(axis,w,True) for w in weights];cov=[data(axis,w,False) for w in weights]
 phasec=ix(flat[1][2][0],(slice(None),3));phases=ix(flat[1][3][0],(slice(None),3))
 cosk=I(np.array([1,0,-1,0])[klist[:,3]])
 Ctot=zero(());Atot=zero(())
 for start in range(0,len(klist),bs):
  sl=slice(start,min(start+bs,len(klist)));pi=pidx[sl];nb=len(pi)
  for c in range(3):
   cv=jix(cov[c],sl)
   for a,b,t in trans[c]:
    Up,Rp,Cp,Sp=[jix(x,pi) for x in flat[a]]
    Uq,Rq,Cq,Sq=[jix(x,(None,slice(None))) for x in flat[b]]
    invR=ji(js(Rp,Rq))
    for mu in range(4):
     # minus b*T/(Rp+Rq), T=i*t
     bc=scale(js(jix(Cq,(slice(None),slice(None),mu)),jix(Cp,(slice(None),slice(None),mu))),.5)
     bi=scale(jd(jix(Sq,(slice(None),slice(None),mu)),jix(Sp,(slice(None),slice(None),mu))),.5)
     facre=scale(jm(bi,invR),t);facim=scale(jm(bc,invR),-t)
     for nu,rho in itertools.combinations([x for x in range(4) if x!=mu],2):
      wedge=jd(jm(jix(Up,(slice(None),slice(None),nu)),jix(Uq,(slice(None),slice(None),rho))),jm(jix(Up,(slice(None),slice(None),rho)),jix(Uq,(slice(None),slice(None),nu))))
      re=jm(facre,wedge);im=jm(facim,wedge)
      xyre=scale(jrsum([add(mul(re[j],phasec),mul(im[j],phases)) for j in range(3)],1),1/V)
      xyim=scale(jrsum([sub(mul(im[j],phasec),mul(re[j],phases)) for j in range(3)],1),1/V)
      Ctot=js(Ctot,scale(jrsum(jm(norm2(xyre,xyim),cv),0),8/V))
   if c==1:
    for mu in range(4):
     for nu,rho in itertools.combinations([x for x in range(4) if x!=mu],2):
      acre=zero((nb,));acim=zero((nb,))
      for a,b,t in trans[c]:
       Up,Rp,Cp,Sp=[jix(x,pi) for x in flat[a]]
       Uq,Rq,Cq,Sq=[jix(x,(None,slice(None))) for x in flat[b]]
       invR=ji(js(Rp,Rq))
       bc=scale(js(jix(Cq,(slice(None),slice(None),mu)),jix(Cp,(slice(None),slice(None),mu))),.5)
       bi=scale(jd(jix(Sq,(slice(None),slice(None),mu)),jix(Sp,(slice(None),slice(None),mu))),.5)
       facre=scale(jm(bi,invR),t);facim=scale(jm(bc,invR),-t)
       wedge=jd(jm(jix(Up,(slice(None),slice(None),nu)),jix(Uq,(slice(None),slice(None),rho))),jm(jix(Up,(slice(None),slice(None),rho)),jix(Uq,(slice(None),slice(None),nu))))
       acre=js(acre,scale(jrsum(jm(facre,wedge),1),1/V))
       acim=js(acim,scale(jrsum(jm(facim,wedge),1),1/V))
      ax=jm(norm2(acre,acim),cv);ax=[mul(v,ix(cosk,sl)) for v in ax]
      Atot=js(Atot,scale(jrsum(ax,0),4/V))
 return Ctot,Atot,js(Ctot,Atot)
for axis in [0,3]:
 t=time.time();r=run(axis);print('AXIS',axis,'cross',r[0],'ax',r[1],'sum',r[2],'time',time.time()-t,flush=True)

```

## 6. Independent full spin momentum-pair checker

This separate code uses the actual spin matrices and direct divided differences instead of the scalar axial simplification; sums Frobenius mismatch and axial singleton. It was run independently and gave the θ² values in §4. The nonzero entries of Tc are exactly the table in §2; this exploratory checker constructs them from Wc and uses a tiny threshold only to select the analytically known transitions; the certified scalar interval code uses exact transitions and no threshold.

```python
import numpy as np,itertools,time
N=4;V=N**4
ks=np.array(list(itertools.product(range(N),repeat=4)),int)
qmask=ks.copy()
klist=ks[1:]
pidx=((klist[:,None,:]+qmask[None,:,:])%N)@np.array([N**3,N**2,N,1])
weights=[1,0,-1]
Wc=np.array([[1/np.sqrt(2),0,1/np.sqrt(2)],[1j/np.sqrt(2),0,-1j/np.sqrt(2)],[0,1,0]],complex)
def cross(v):return np.array([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]],complex)
Tc=np.array([Wc.conj().T@(-2*cross(Wc[:,i]))@Wc for i in range(3)])
print('Tc',Tc,flush=True)
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]],complex),np.array([[1,0],[0,-1]],complex)]
G=[np.block([[np.zeros((2,2)),-1j*s],[1j*s,np.zeros((2,2))]]) for s in sig]
G.append(np.block([[np.zeros((2,2)),np.eye(2)],[np.eye(2),np.zeros((2,2))]]))
G=np.array(G);eye=np.eye(4,dtype=complex);J=np.array([[0,1],[-1,0]]);C=np.block([[-J,np.zeros((2,2))],[np.zeros((2,2)),J]]);Ci=-C;G5=np.diag([1,1,-1,-1]);BA=np.array([C@g@G5 for g in G])
def mul(a,b):return np.stack([a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[1]*b[1]+a[2]*b[0]])
def mm(a,b):return np.stack([a[0]@b[0],a[0]@b[1]+a[1]@b[0],a[0]@b[2]+a[1]@b[1]+a[2]@b[0]])
def inv(a):
 R=1/a[0]
 return np.stack([R,-a[1]*R**2,a[1]**2*R**3-a[2]*R**2])
def sqrt(a):
 r0=np.sqrt(a[0]);r1=a[1]/(2*r0);r2=(a[2]-r1*r1)/(2*r0)
 return np.stack([r0,r1,r2])
def dag(a):return a.conj().swapaxes(-1,-2)
def norm2(a):return mul(a,a.conj()).real
def scmat(s):return s[...,None,None]
def data(axis,w,AP=True,dtype=np.complex128):
 rt=np.empty((),dtype=dtype).real.dtype.type
 q=np.sqrt(rt(.5))
 sn=np.array([q,q,-q,-q] if AP else [0,1,0,-1],dtype=rt)
 cs=np.array([q,-q,-q,q] if AP else [1,0,-1,0],dtype=rt)
 kk=ks if AP else klist
 sb,cb=sn[kk],cs[kk];lam=np.zeros(4,dtype=rt);lam[axis]=rt(2*w)/N
 ss=np.stack([sb,cb*lam,-sb*lam**2/2]);cc=np.stack([cb,-sb*lam,-cb*lam**2/2])
 W=-cc.sum(axis=-1);W[0]+=3
 if not AP:
  L=-2*cc.sum(axis=-1);L[0]+=8;return inv(L)
 R=sqrt(mul(W,W)+mul(ss,ss).sum(axis=-1));Vspin=np.einsum('...m,mij->...ij',ss,G.astype(dtype))
 A=scmat(W)*eye+1j*Vspin;Rplus=R+W
 K=-1j*mul(Vspin,scmat(inv(Rplus)));K[0]+=eye
 E=cc+1j*ss
 return A,K,R,E
def run(axis,dtype=np.complex128,bs=12):
 # actual sign structure, complex128 or clongdouble internal
 flat=[data(axis,w,True,dtype) for w in weights]; cov=[data(axis,w,False,dtype) for w in weights]
 phase=flat[1][3][0,:,3].conj() # e^-iq4, no holonomy
 cosk=data(axis,0,False,dtype) # not cos; periodic exact explicit below
 cosk=np.array([1,0,-1,0])[klist[:,3]]
 out=np.zeros(3,dtype=np.empty((),dtype=dtype).real.dtype);crossout=np.zeros_like(out);axout=np.zeros_like(out)
 for start in range(0,len(klist),bs):
  sl=slice(start,min(start+bs,len(klist)));pi=pidx[sl];nb=len(pi)
  for c in range(3):
   transitions=[(a,b) for a in range(3) for b in range(3) if abs(Tc[c,a,b])>1e-12]
   for mu in range(4):
    crosspart=np.zeros((3,nb),dtype=out.dtype);ax=np.zeros((3,nb,4),dtype=dtype)
    for a,b in transitions:
     Ap,Kp,Rp,Ep=[x[:,pi] for x in flat[a]]
     Aq,Kq,Rq,Eq=[x[:,None] for x in flat[b]]
     e_q=scmat(Eq[...,mu]); e_p=scmat(Ep[...,mu].conj())
     # derivative A, A† in left-Maurer complex mode, factor T_ab outside
     dA=(-e_q*(eye-G[mu])+e_p*(eye+G[mu]))/2
     dAdj=(-e_q*(eye+G[mu])+e_p*(eye-G[mu]))/2
     dH2=mm(dag(Ap),dA)+mm(dAdj,Aq)
     droot=-mul(dH2,scmat(inv(mul(mul(Rp,Rq),Rp+Rq))))
     dD=(mul(dA,scmat(inv(Rq)))+mm(Ap,droot))/2
     dS=mm(mm(Kp,dD),Kq)@Ci*Tc[c,a,b]
     Sxy=np.sum(dS*phase[None,None,:,None,None],axis=2)/V
     diff=Sxy[...,:2,2:]-Sxy[...,2:,:2].swapaxes(-1,-2)
     crosspart+=norm2(diff).sum(axis=(-1,-2))
     if a==b:
      S0=np.sum(dS,axis=2)/V
      ax+=np.einsum('...ij,mij->...m',S0,BA)/2
    axpart=norm2(ax).sum(axis=-1)*cosk[sl][None,:]
    cv=cov[c][:,sl]
    crossout+=np.sum(mul(crosspart,cv),axis=1)/V
    axout+=np.sum(mul(axpart,cv),axis=1)/V
  #print(axis,start,crossout,axout,flush=True)
 out=crossout+axout
 return crossout,axout,out
for axis in [0,3]:
 t=time.time();r=run(axis);print('AXIS',axis,'cross',r[0],'ax',r[1],'sum',r[2],'time',time.time()-t,flush=True)

```

For the final interval combination, use exact fixed-point integer scale10^32; conservative rational endpoints G0=[633437287110198,633437287110428]/10^19, G2_s=[351120122619222,351120122619440]/10^19, G2_t=[−297076184709356,−297076184707925]/10^20. M0=[2964399240055824519507689527842,2964399240055824519507689527845]/10^32, m_avg/M0=[−705824812418893634856530867606,−705824812418893634856530867503]/10^32. H_harmonic=[20835431981617214514429442500,20835483394086272700067303043]/10^32. With π∈[314159,314160]/10^5, apply standard signed integer outward floor/ceiling and integer square root as in previous memo's BigInt code to Gavg=(3G2_s+G2_t)/4, Gdiff=Gavg−G0 m_avg/M0, H_normal=−3 sqrtπ Gdiff/(sqrt2 M0), H=H_normal+H_harmonic, HR=−H/4. Final integer endpoints HR=[77356675912755831301410631897,77356820173092184973485879840]/10^32. This pins every input to the final coefficient interval without relying on printed decimal rounding. Note: λ−=0 vacuum issues or physical energy filters do not enter this finite-N raw calculation.
