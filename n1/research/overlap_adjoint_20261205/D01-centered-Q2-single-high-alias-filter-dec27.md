# Centered native predictor Q2 has a product alias filter for one high wave
Signed independent Dot Dot D01 lane, Dec27 2026. Research-only. Distinct from rooted δS adverse row in D01-current-pole-amputation-criterion-dec27.md §14. No physical current coefficient or score.
Exact source: November pinned PDF SHA256 1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24, §7.1, §8.7 and §9.2–9.6 (9.11),(9.15),(9.31),(9.34); actual centered native Q2 query D01-native-Q2-Fourier-noise-cubic-query-dec27.md, replayed earlier against actual quaternion minimizing predictor. Here the external field has one smooth wave p/L with bounded coarse p, or its fixed-order external momentum derivatives at p=0 including constant radial curvature. The high wave is k=(P+2πl)/L with P in a fixed bounded coarse cube and alias l in the native fine centered cube.

## 1. Uniform one-high-wave filter
In the actual centered frame construction, each first/second path tensor is an average over centered box x with weight b_L^J, and over the spectator z with the uniform cubical patch width n≍C_J L. The path is coordinate-order averaged; products from one path use shared ordering. Consider only ONE internal high wave k and any one external soft wave. At each high-wave link insertion of direction μ, its coordinate in every ν≠μ is either xν or zν (possibly xν+L for coarse bond/frame translate). Thus the factor exp(i kν coordinate) belongs to one of these averaged coordinate variables. Derivatives in external coarse p give only fixed powers of (x,z,path coordinate)/L. After summing the variables, that factor supplies a normalized box or uniform spectator Fourier transform, possibly with a fixed normalized derivative. Uniform bounds, for P fixed and sufficiently small fixed external complex strip, are
|L^{-r}∂_k^r U_n(k_i + soft_i)| ≤ C_{J,r}(1+|l_i|)^{-1},
|L^{-r}∂_k^r b_L(k_i+soft_i)^J| ≤ C_{J,r}(1+|l_i|)^{-J}.
They are direct derivatives of the normalized geometric sine ratios on native aliases, with n/L bounded, and the removable near-zero cases cost C. Product powers of spectator means and centering means do not alter this argument: the one high wave still selects exactly one spatial variable for each coordinate; other factors carry only soft wave or constants. If the high phase lies in a separately averaged spectator, apply its filter at that inner average. If it lies in x, apply the outer filter. If a centering coefficient has already averaged x, its high phase has already been filtered. Thus there is at least one (1+|l_i|)^-1 for EACH transverse coordinate ν≠μ, not merely the coordinates preceding μ in a fixed-root path.

For the insertion coordinate μ, perform its high geometric path sum by summation by parts. Over O_J(L) signed consecutive unit links, exp(ikμ t) with a smooth soft/normalized polynomial weight has boundary+total variation O_J(1) times 1/|1−exp(ikμ)|, hence C_J L/(1+|lμ|) for nonprincipal aliases. Near principal use the direct O_J(L) bound. For two ordered insertions on this same axis, summing the soft insertion before or after the high insertion gives a weight with max and total variation O_J(L), so the bound is C_J L²/(1+|lμ|). Additional fixed external coarse derivatives retain these orders since all normalized positions are bounded O_J(1). For two different axes, the extra soft insertion costs O_J(L) and does not remove any high phase factor. This also proves the bound at the removable same-axis divided differences in the exact native Fourier code, without termwise division by the vanishing soft denominator.

For root-independent centered Q1 and centered Q2, after dividing by their unweighted elementary size L or L², respectively, every term therefore has bound
C_J ∏_{i=1}^4 (1+|l_i|)^−1.
This includes first external momentum derivatives of Q2 (constant radial F). The constants also absorb the finite path order average, finite types, native SU2 commutator factors and bond phase translations. The actual centered frame mean's second derivative consists of finitely many products of first path means, one second path mean and their centering corrections (the explicit Q2 algebra in the companion exact code), so the same one-high-phase argument applies. No two high waves may be inserted in this bound: their phases can cancel. The centered Q2 code simplification at scalar level is
mean(ac)=mean(bc)=mean(brc)=0,
Q2_center=mean[rc+(pb−pa) ac bc+(1+pb)x bc−(1+pa)ac y],
where x/y are direct long bond path rows, pa/pb are coarse bond phase shifts, ac/bc are centered first frame rows. This makes explicit that no fixed root coordinate appears before averaging. The result is a square-summable high-input alias row. In contrast, in the actual rooted spin δS one endpoint is fixed: for that row all coordinates following the high insertion can remain at the root and produce no averaging factor. Its Ω(sqrt L) adverse fixture remains valid.

## 2. Precise use for the low-rank covariance comparison
November (9.34) low-rank branch consists of differentiated Z1* π Z1, coarse/frame maps and resolvents. The centered gauge bond Q2 radial derivative row above is filtered in the one fine input alias, uniformly prior to L. It can be paired with an adverse spin path row under refined component bounds: the pointwise adverse row is C/(1+|l|) in energy units. Then the absolute sum of C/(1+|l|) times ∏i(1+|l_i|)^-1 is uniformly bounded, since partition by the coordinate with largest |l_i|; its own factor has additional 1/(1+|l_i|), and the remaining coordinates give at worst O(log^3(2+|l_i|)), resulting in ∑_{n≥1} log^3(n+2)/(1+n)^2. The same statement holds with any stronger filter. This is better than Cauchy–Schwarz using only the row ℓ² norms and prevents the √L adverse loss at the direct low-rank factor.
The missing condition is that the actual **complete** weighted inverse/covariance difference between Q and Qaux, with frame-root shear restored, preserve such component control for every low-rank factor before and after the resolvents and their external derivatives. The trace norm (9.34) alone does not give this; nor does the above bound cover the regulator-tail branch automatically. Root conversion of centered predictor includes high-row evaluation at the root (ar×qb), which has no outer averaging and need not obey any strong alias filter. It must be included as an exact covariance/frame coordinate shear in the full grouped source, not counted as a centered fine-link Hessian derivative. This is the precise remaining supplier for using this estimate in the actual critical Fλ stationary coefficient. We do not claim the full γ bound.

## 3. Reproducible numerical diagnostic
Using native exact Q2 Fourier implementation already independently replayed, set internal polarization μ=0, P=(.33,.41,.27,.53), l=(1,floor(L/3),floor(L/4),floor(L/5)), L=9,27,81. External p finite difference step .005 in coarse units (small generic base to avoid removable zero denominators), compare antisymmetric derivatives ∂pν Q2(Aμ,Bσ)−∂pσ Q2(Aμ,Bν), normalized by L². Selected (ν,σ,ρ) cases (0,1,2),(0,1,1),(1,2,0),(1,2,1),(0,3,0),(0,3,2). Maximum absolute values around 5.10e−17, 5.42e−18, 1.33e−18 respectively; two step comparison .01,.005 stable in dominant row, while smaller rows near cancellation are only diagnostics. This is compatible with the exact product filter, but the proof above is not inferred from these small numbers.
The test code follows; native code itself is the earlier verified implementation (L generalized only by changing the odd cube dimensions and weights).
```python
import numpy as np,itertools as it
from collections import defaultdict
from math import pi
L=3;J=6;ALL=15;perms=list(it.permutations(range(4)));n=((2*J+6)*L)|1;grid=np.arange(n)-n//2
w=np.array([1.])
for _ in range(J):w=np.convolve(w,np.ones(L)/L)
w0=np.zeros(n);z0=(n-len(w))//2;w0[z0:z0+len(w)]=w
# dictionary key (kx,kz,lx,lz), each mask with wave coordinates.
def add(*args):
 out=defaultdict(complex)
 for D,c in args:
  for key,v in D.items():out[key]+=c*v
 return dict(out)
def mul(A,B):
 out=defaultdict(complex)
 for a,u in A.items():
  for b,v in B.items():
   assert not any(x&y for x,y in zip(a,b))
   out[tuple(x|y for x,y in zip(a,b))]+=u*v
 return dict(out)
def first_path(k,mu,order,which):
 before=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu;c=1/(2j*np.sin(k[...,mu]/2));a=before|s;b=before
 def key(mask):return (ALL^mask,mask,0,0) if which==0 else (0,0,ALL^mask,mask)
 return {key(a):c,key(b):-c}
def second_path(k,l,mu,nu,order):
 u=first_path(k,mu,order,0);v=first_path(l,nu,order,1)
 if mu!=nu:return mul(u,v) if order.index(nu)<order.index(mu) else add((mul(u,v),-1))
 # r=BA−AB, same-axis D formula with prefix. D_{k+l} − e^{ik/2} D_l etc.
 b=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu
 def key(a,c):return (ALL^a,a,ALL^c,c)
 dk={key(b|s,b):1/(2j*np.sin(k[...,mu]/2)),key(b,b):-1/(2j*np.sin(k[...,mu]/2))}
 dl={key(b,b|s):1/(2j*np.sin(l[...,mu]/2)),key(b,b):-1/(2j*np.sin(l[...,mu]/2))}
 dkl={key(b|s,b|s):1/(2j*np.sin((k[...,mu]+l[...,mu])/2)),key(b,b):-1/(2j*np.sin((k[...,mu]+l[...,mu])/2))}
 ab=add((dkl,1/np.expm1(1j*k[...,mu])+.5),(dl,-np.exp(1j*k[...,mu]/2)/np.expm1(1j*k[...,mu])))
 ba=add((dkl,1/np.expm1(1j*l[...,mu])+.5),(dk,-np.exp(1j*l[...,mu]/2)/np.expm1(1j*l[...,mu])))
 return add((ba,1),(ab,-1))
def meanZ(A,k,l,w):
 out=defaultdict(complex)
 for (ax,az,bx,bz),v in A.items():
  wt=1
  for i in range(4):wt=wt*MOM[int(w is w0),i,(az>>i)&1,(bz>>i)&1]
  out[ax,0,bx,0]+=v*wt
 return dict(out)
def meanX(A,k,l,w):
 out=0j
 for (ax,az,bx,bz),v in A.items():
  assert az==bz==0
  wt=1
  for i in range(4):wt=wt*MOM[int(w is w0),i,(ax>>i)&1,(bx>>i)&1]
  out+=v*wt
 return out
def moveXZ(A):return {(0,ax,0,bx):v for(ax,az,bx,bz),v in A.items()}
def q2v(k,l,mu,nu,rho,rooted=False):
 global MOM
 freq=k[..., :,None,None]*np.arange(2)[None,:,None]+l[..., :,None,None]*np.arange(2)[None,None,:]
 freq=(freq+pi)%(2*pi)-pi
 uni=np.sinc(n*freq/(2*pi))/np.sinc(freq/(2*pi)); wei=(np.sinc(L*freq/(2*pi))/np.sinc(freq/(2*pi)))**J
 MOM=np.moveaxis(np.stack([uni,wei],axis=-4),(-4,-3,-2,-1),(0,1,2,3))
 def fm(k,mu,which):
  A=add(*[(first_path(k,mu,o,which),1/24)for o in perms]);return add((meanZ(A,k0,l0,np.ones(n)/n),-1)),A
 global k0,l0;k0,l0=k,l
 a,u=fm(k,mu,0);b,v=fm(l,nu,1)
 r=add(*[(second_path(k,l,mu,nu,o),1/24)for o in perms])
 br=add((meanZ(add((r,1),(mul(u,moveXZ(b)),1),(mul(v,moveXZ(a)),-1)),k,l,np.ones(n)/n),-1))
 za=-meanX(a,k,l,w0);zb=-meanX(b,k,l,w0);zab=-meanX(br,k,l,w0)
 Z={(0,0,0,0):1}
 ac=add((a,1),(Z,za));bc=add((b,1),(Z,zb));brc=add((br,1),(Z,zab),(b,-za),(a,zb))
 pa=np.exp(1j*k[...,rho]*L);pb=np.exp(1j*l[...,rho]*L)
 def D(k):return np.expm1(1j*k*L)/(2j*np.sin(k/2))
 x={(ALL,0,0,0):D(k[...,rho])}if mu==rho else {}
 y={(0,0,ALL,0):D(l[...,rho])}if nu==rho else {}
 if mu==nu==rho:
  ka=k[...,rho];la=l[...,rho];d=D(ka+la)
  rc={(ALL,0,ALL,0):(d-np.exp(1j*la/2)*D(ka))/np.expm1(1j*la)-(d-np.exp(1j*ka/2)*D(la))/np.expm1(1j*ka)}
 else:rc={}
 AQ=add((ac,1-pa),(x,1));BQ=add((bc,1-pb),(y,1))
 Q2=add((brc,1-pa*pb),(rc,1),(mul(ac,y),-1),(mul(bc,x),1),(mul(add((ac,1),(x,1)),bc),pb),(mul(add((bc,1),(y,1)),ac),-pa))
 qa=meanX(AQ,k,l,w0);qb=meanX(BQ,k,l,w0);q2=meanX(Q2,k,l,w0)
 if rooted:
  ar=sum(ac.values());br1=sum(bc.values());br2=sum(brc.values())
  # (-h) Q (h' translated), including vector cross products
  q2+=(-1+pa*pb)*br2 + ar*qb-br1*qa -(-ar+qa)*(pb*br1)+(-br1+qb)*(pa*ar)
 return q2,qa,qb


import sys
P=np.array([.33,.41,.27,.53]);h=.005
for LL in (9,27,81):
 L=LL;n=((2*J+6)*L)|1;w=np.array([1.])
 for _ in range(J):w=np.convolve(w,np.ones(L)/L)
 w0=np.zeros(n);z0=(n-len(w))//2;w0[z0:z0+len(w)]=w
 li=np.array([1,int(L/3),int(L/4),int(L/5)]);k=(P+2*pi*li)/L
 b=np.array([.007,.011,.013,.017])
 print("L",L,"l",li,flush=True)
 for hh in (.01,.005):
  def diff(nu,sig,rho):
   pp=b*hh;pp[nu]+=hh
   pm=b*hh;pm[nu]-=hh
   a=q2v(k,pp/L,0,sig,rho,False)[0]
   z=q2v(k,pm/L,0,sig,rho,False)[0]
   return (a-z)/(2*hh*L*L)
  vals=[]
  for nu,sig,rho in [(0,1,2),(0,1,1),(1,2,0),(1,2,1),(0,3,0),(0,3,2)]:
   vals.append(diff(nu,sig,rho)-diff(sig,nu,rho))
  print(hh, np.array(vals),flush=True)
```

## 4. Alternative centered gauge completion: flat coercivity and filtered resolvents
This avoids the unfiltered fine-frame left inverse X in November (9.9), at the cost of using a different exact auxiliary gauge slice rather than silently changing the actual source. Let R=Rtot=(R_U,r̂_U) be the actual centered joint gauge tangent from (9.5)–(9.8); fine links and coarse compensating frame carry their stated counting norms. Define
L' = R_U† P_f + L² r̂_U† P_c,
G'=L'R=R_U† R_U+L² r̂_U†r̂_U,
Q'=H_joint+L'†L'.
All symbols are ordinary real tangent maps at a background, continued holomorphically only for the germ. Unlike the original L in (9.9), no fine-site X from the unaveraged frame is used.

At flat r̂_0=−Qbox; the normalized counting alias row is r_l=L^{-2} b_L(k_l)^J (with the unitary midpoint phase). Put M=(Δ+μ²) on sites, μ=L^{-1}. Then M^{-1/2}G'M^{-1/2}=D+v†v with D_l=Δ_l/(Δ_l+μ²), v_l=L r_l/√(Δ_l+μ²). For nonprincipal aliases D_l≥c, while the principal |v_0|≥c_J at all p in the fundamental coarse cube by the uniform principal box bound. Also |v_l|≤C_J ω(l)/(1+|l|) with rapidly decaying product box filter and fixed finite types. Splitting principal and nonprincipal gives uniform lower bound: high part is positive definite, and Schur complement on principal equals D_0+|v_0|²/(1+v_high D_high^{-1}v_high†)≥c_J. The corresponding upper bound is immediate. The same block inverse proves both M G'^{-1} and G'^{-1}M bounded in ordinary counting norm. Indeed inverse of the weighted matrix has bounded diagonal part plus rank-one/rank-two products of v_high multiplied by bounded D_high^-1 and principal coordinate; conjugating these by M^{±1/2} introduces only ratio √[(Δ_l+μ²)/(Δ_m+μ²)]≤C (1+|l|)/(1+|m|), compensated by the displayed filter. This argument does not infer the unweighted inverse bound merely from Loewner order.

Use M_joint from the November quotient coercivity (fine link weight Δ+μ², coarse frame weight identity). M_joint^{1/2} R M^{-1} is bounded: the fine part is the diagonal √(Δ+μ²)d_0/ (Δ+μ²), and the coarse part is r_l/(Δ_l+μ²), a square summable filtered row. Thus M_joint^{1/2}R G'^{-1} is bounded. L'M_joint^{-1/2} is bounded since the fine part is d_0†/(Δ+μ²)^{1/2}, and the coarse part L²r† has bounded counting norm. Therefore P'=1−R G'^{-1} L' is bounded in M_joint and projects onto ker L'. At the stationary point H_joint R=0 by exact gauge invariance. For w=P'v, choose the original completion projection P=1−R G_U^{-1}L and w_old=Pw. Then P'w_old=w, and H_joint(w_old)=H_joint(w). Original Q coercivity (9.20) gives ||w_old||_M≤C H_joint(w)^1/2. Since P' bounded, ||w||_M≤C H_joint(v)^1/2. The complementary gauge part R G'^{-1} L'v has M norm ≤C ||L'v||. Hence Q'≍M_joint with constants before L. This is the exact flat quotient covariance bound for the alternative completion; no spectral gap of unrestricted physical gauge measure is claimed.

In energy-weighted alias coordinates, Q'_0 is diagonal local fine K+R_U R_U† and coarse fixed space, plus filtered finite-rank factors from Z1 and r̂. To make the diagonal reference invertible choose a unit weighted principal-alias mass (finite rank) and coarse identity, subtract those back as finite-rank terms. Then Q'_weighted = D+UV† with D diagonal uniformly bounded/invertible and U,V filtered. For a filtered b (product alias bound of §1), its inverse x satisfies x=D^-1[b−UV†x]. Coercivity controls ||x||₂ and this equation implies the pointwise product filter on x. This proves filter preservation under both left and right resolvents, not just trace norm. Terms of the alternative local auxiliary with a massive T_U^j tail are diagonal at flat and decaying in each alias, so can be absorbed in the local reference/resolvent identity with the same argument, or treated as separate diagonal decaying terms.

At a first constant radial curvature external background, strip the exact endpoint phase on every gauge-covariant fine local kernel (the triangle rule of 944math's radial note). Its local derivative is translation invariant, hence diagonal in full fine momentum; external coarse momentum derivatives of flat diagonal/filtered factors retain their product filters (normalized momentum derivative of the fixed box/spectator sine ratio). The derivative of r̂ is filtered too: under fixed fine gauge t_x, weighted-centered frame changes by c_y on the left and t_x^{-1} on the right, where c_y solves the weighted-log-zero condition. With h_x=log ĥ_x and gauge parameter u_x, BCH gives
0=Σw_x [h_x+c_y−u_x+½[c_y+u_x,h_x]+...].
Since Σw h_x=0, the derivative in one soft background of c_y is −½Σw_x[u_x,h_x] (with consistent left/right convention), besides flat Σw_xu_x. The high site tangent u_x is averaged on EVERY coordinate with a soft h_x, giving full box filter. The compensating frame derivative is r̂, with an additional bounded coarse-frame conjugation if nontrivial. Thus all differentiated coarse low-rank factors retain a product alias filter.

Finally H_joint=Hloc+κ Z1†π Z1+Σ J_Z,b Z_{b,2}. At flat the mismatch J_Z,b vanishes. Its derivative on constant radial F also vanishes exactly: stationary linear B−Q1 A0 B=κ^{-1}K_c B, and K_c=d†H d with constant translation-invariant metric kills affine B (dB constant and d† of constant zero). Thus the derivative of this last term requiring a two-high-wave Z2 is absent in this reader. The remaining derivative consists of local radial diagonal terms and filtered low-rank products from Z1_B, π_B, r̂_B and R_U local derivative, including the derivative triangle terms. Inverse differentiation −Q'^{-1}Q'_B Q'^{-1} retains filtered low-rank factors by the preceding equation, and local diagonal terms plus filtered low-rank corrections when expanding around the diagonal reference. At this constant-curvature test no general two-internal-high filter is needed. This gives a genuine refinement of the fixed-L covariance factors underlying (9.34). It is conditional on using the alternative centered completion and the complete gauge-covariant constant-curvature source, not an identity of isolated components in the original tree/rooted Hessian.

## 5. Exact normalized gauge slice insertion and relative mean cancellation
At real finite period, for any stationary representative with coarse B fixed, use relative left increments a in the joint fine-link and compensating-frame group coordinates. Define gauge fixing F_B(a)=L'_B a with L'_B constructed from the stationary gauge tangent. At identity of the chart the derivative along gauge orbit is G'_B=L'_B R_B, invertible by above and analytic continuation near flat. By the finite-dimensional implicit-function theorem the gauge parameter can be changed to F_B on the local orbit. Multiplying the density by exp(−||F_B||²/(2ε²)) det(D_g F_B) and dividing by the corresponding positive Gaussian integral gives an exact normalized gauge-fixing insertion on the local branch (choose a compact smooth cutoff as function of F in its common coordinate neighborhood; its formal Taylor integrals differ from unrestricted Gaussian only by exponentially small tails at each fixed finite period). Derivatives D_g use left site gauge tangents and Haar, so the Jacobian is the one needed for Haar change of variables. For gauge-invariant complete data this is the same local quotient integral. Its quadratic Hessian is Q'_B and its determinant satisfies the usual gauge tangent square-completion identity with log det G'_B subtracted, exactly as November (9.27) for original L. The equality here is at the complete formal marked integral with all FP/Haar/source chart derivatives included; replacing the isolated Q covariance without changing source/mean charts is not justified.

The benefit of this choice for the critical lowest current read is an exact relative mean statement. Under any fixed real background gauge transformation (fine and coarse/root) the stationary representative transforms by that gauge, relative left increments transform linearly by adjoint action at each initial site, R,L' intertwine (the weight L² is scalar in color), and F_B transforms by site adjoint. The Gaussian cutoff, norm, FP determinant and Haar all transform covariantly. The same holds for gauge-invariant scalar source-free spin normalization (occupied empty coefficient in the paired frame) and regular scalar action; positive-degree spin graph terms remain separate source insertions. Thus the normalized scalar mean of a at B=0 is zero by global color (all its coefficients vanish), and at every pure-gauge B it remains zero after actual background transport. Differentiating the formal weak-order-two relative mean m_rel(B) gives m_rel(d_c φ)=0. At fixed L Q' and G' gapped in cell units, its relative mean coefficient is analytic in external coarse momentum (all action/source-free scalar jets and inverse kernels have uniform fixed-L connected norm). This identity on p=dφ for arbitrary small p implies m_rel(p)=O(|p|) for each residue/component. Therefore the actual marginal Fλ read of the mean term is zero: at B=0 the linear one-spin source J'_a is the ordinary fine linear curl times the flat projected open spin, since raw F(0)=0; the uniform child sum with constant external spin sees only its principal soft alias. Its curl contributes another p/L and the principal derivative is O(p²), annihilated by the first curvature moment. The nonprincipal open end aliases vanish at p=0 to their fixed box order and have zero first curvature read. Terms of scalar order two multiplying the deterministic J_0 cancel by normalized expectation. This argument is for ordinary relative left coordinates, not the raw additive link log, whose nonzero −(2/3)c_e mean under pure gauge is the BCH chart conversion already present in the actual relative source Hessian. It also does not set positive-degree spin W/E contractions to zero; those remain in the same-history marked coefficient.

The exact local gauge-fixing change and the mean argument establish the complete unmasked formal scalar chart part. The actual cutoff/tag/mask supported mark may not permit this new gauge completion without explicit common support or a quantitative rare error; a finite physical source coefficient cannot be claimed until that bridge and the full occupied/marked coefficient are included. The proof is at fixed finite auxiliary history followed by the usual periodized connected-kernel limits, not a dimension-uniform global chart partition theorem.

## 6. Correction of centered chart shear and covariant nonlinear gauge function (adopt instead of F_B=L'_B a in §5)
Independent audit Dot independent Ward lane and Dot D01 lane, Dec27. The original centered compensating frame coordinate Φ̂ has a fine-gauge transformation depending on U through recentering. Thus its full relative group increments do not transform by a fixed orthogonal adjoint matrix; the proposed linear centered gauge condition in §5 is not in itself background covariant. Do not use the mean-zero conclusion from that choice. The following corrected covariant nonlinear gauge function has exactly the flat L' and filtered linear derivative required in §4.

Let h_phys,yx(U,Φ)=Φ_y h_root,yx(U)=Φ̂_y ĥ_yx(U), i.e. the actual compensating frame product in November §9.2. Fix a stationary background (U_*,Φ_*) at the given coarse B. Let a_f be the ordinary fine left relative logarithm log(U U_*^{-1}) on links, and define the new coarse auxiliary relative coordinate
ξ_y(U,Φ;U_*,Φ_*)=Σ_x w(x−Ly) log[h_phys,yx(U,Φ) h_phys,yx(U_*,Φ_*)^{-1}].
Use the same actual frame patches/weights and analytic identity logarithm. Under any fixed real fine and coarse background gauges t_x,t'_y (applied to both actual variables and the stationary background), h_phys transforms by t'_y h_phys t_x^{-1}. Hence a_f→Ad(t_initial)a_f and ξ_y→Ad(t'_y)ξ_y exactly, even though the centered factors individually undergo a recentering shear. Define r_B to be the infinitesimal fine gauge derivative of ξ at the stationary background:
(r_B u)_y = −Σ_x w(x−Ly) Ad(h_phys,yx(U_*,Φ_*))u_x.
This transforms as a fine-site to coarse-frame covariant map. Use the nonlinear gauge function
F_B(U,Φ)=R_{U_*}† a_f + L² r_B† ξ.
Here the adjoints are counting adjoints in the fixed orthonormal Lie coordinates, fine left tangents for R_U and coarse frame Lie coordinate for r_B. They intertwine under background orthogonal adjoints, so F_B is an exact covariant fine-site Lie variable. This solves the nonorthogonal centered shear problem, rather than declaring the old linear gauge function invariant.

At flat background h_phys=1, ξ derivative on any centered joint tangent is exactly the coarse frame increment χ: write b_x=log ĥ_yx and use Σ w b_x=0, so Σ w δb=0. Thus D F_0=R_0†P_f + L²(-Qbox)†P_c, exactly previous L'. At arbitrary stationary background D_g a_f=R_U and D_g ξ=r_B, so D_g F_B=G'_B=R_U†R_U+L²r_B†r_B. Uniform flat coercivity and quotient projection proof of §4 applies unchanged (G' positive at real flat) and extends as a local analytic germ. The flat Hessian of the Gaussian gauge penalty is (D F_B)†(D F_B); nonlinear F adds cubic etc only in the mean correction and FP terms, not the prescribed flat covariance. At first external radial derivative all new coarse-row factors retain product alias filtering. Indeed write h_phys=Φ̂ exp b_x and differentiate at the stationary base:
D ξ = χ + Ad(Φ̂) Σ w [δ e^{b_x} e^{-b_x}]
= χ + Ad(Φ̂) (½Σ w [b_x,δb_x]+O(b² δb)),
because weighted log-zero gives exact Σw δb=0 at all backgrounds. Its one-background derivative is a weighted average of one soft b_{x,B} times actual first centered frame δb_x of the high wave. By §1 each high coordinate is in averaged x or spectator z, hence the product filter. The derivative of r_B itself is −Σw [h_{phys,B}(x),u_x], where h_{phys,B} is soft and the high u_x enters all averaged coordinates, giving the stronger J-box filter. Thus D F_B's first radial derivative differs from that used in §4 only by extra filtered coarse-rank factors. The alternative Q'_B covariance/resolvent argument remains valid with these factors included.

For exact finite local FP insertion use this nonlinear F_B and its actual gauge-orbit derivative, not a linearized determinant. D_g F_B invertible at stationary base implies exact local change of gauge parameter to F_B with Haar left-tangent determinant. The Gaussian in F_B and the FP factor transform covariantly under simultaneous fixed background gauges (all fine-site and coarse-frame adjoint factors are orthogonal and orientation preserving). All gauge-invariant scalar source-free factors transform exactly, including paired occupied empty normalization. Thus the *fine relative link mean* of a_f transforms linearly by Ad(t_x), irrespective of how the centered frame increments transform. It vanishes at flat by global color, hence vanishes at every gauge-transformed pure-gauge stationary background. The formal grade-two fine mean derivative m_f(B) on the actual stationary trajectory therefore kills d_c φ; its gapped connected Fourier kernel is analytic at p=0 at fixed L, so each residue of m_f(p) is O(p). At the lowest current Fλ principal curvature test, the derivative of the raw source with respect to the coarse frame at zero background is zero (F_0=0); only the fine derivative F1(a_f) times constant free open spin contributes to this mean. Its principal curl costs another p and nonprincipal open aliases vanish at the zero external momentum, as in §5. Thus the corrected **fine** relative scalar mean correction vanishes after the first curvature read. No claim is needed about mean of nonlinear centered frame coordinates. The earlier raw additive-log BCH scalar mean from the separate root-gauge score note is untouched and remains a valid different-coordinate identity.

This correction establishes formal unmasked source covariance/mean within the new gauge completion provided all actual relative source and FP jets are retained. The original marked support/tag/mask transport and full spin occupied/source normalization remain separate; no γ or physical D01 closure is claimed from this local comparison. The point requiring independent audit is now the filtered/coercive nonlinear gauge completion itself, not the previously invalid linear-centered covariance assertion.
