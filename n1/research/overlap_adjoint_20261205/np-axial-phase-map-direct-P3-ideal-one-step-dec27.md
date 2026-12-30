# Direct unmasked P3 of the ideal axial phase-transfer defect

Research-only. This evaluates the primitive one-generation smooth ideal source map defect, not total stationary marked normalization or native support-tag result. It complements np-axial-W2-wave-fitted-stationary-generator-dec27.md (signed complete fixed point) and np-axial-W4-soft-residue-grid-and-Cauchy-dec27.md (same tree Gaussian quotient and analytic source rows). Fixed diagnostic L=3,J=6,κ=1, not the admitted large-L numerical cover. No physical NLO or score claim.

## 1. Exact map phase and graph differentiation
Centered substitution Φ(C_S v;η)=Φ(v;S^Tη) (Words, Chain) and phase X→e^{-iaFΓ}X on the ket give
 C_S e^{ia B_{F_f}} = e^{ia B_{F_c}} C_{S_a},
 S_a=e^{iaF_c Γ}S e^{-iaF_f Γ},  ∂_a S_a=i(F_c S−SF_f)Γ,
with F_c(y)=y_μ, F_f(x)=x_μ/L for the physical source scaling a_in=a_out/L. Scalar filled-line phases removed by Words. Thus the fine unit phase vs coarse unit phase is the exact marked variation of the transfer column, not variation of classical K_f. In translational matrix entries ∂ map acts on **spin column only**, at fixed gauge momenta: δS element (y−x/L)S=i/L ∂_kS. On normalized centered K_c=S K_f S^T, neutrality {K_f,Γ}=0 gives
 δK_map=(∂^S_{q_μ} K_c) Γ,
where derivative on both columns moves spin momentum but holds gauge momentum and K_f fixed. Fourier transpose uses analytic adjoint at base real S; for its displacement derivative opposite sign, already contained in this formula. This fixes the sign fine phase minus coarse phase.

Let H0 free occupied projector at output, Q0=1−H0. On the punctured domain use plus graph X=P_- K_c P_+. Define N=Q0P_-(K_c−K_c^0)P_+H0, B=H0P_-(K_c−K_c^0)P_+H0. Then exact output graph over H0 is Y=N(1+B)^−1. Derived by projecting occupied inclusion (u,Xu) onto H0 and Q0 and taking ratio. For mark N_m=Q0P_-δK_map P_+H0, B_m=H0P_-δK_map P_+H0,
 M=N_m T−N T B_m T, T=(1+B)^−1.
This graph identity retains all nonlinearity from occupied normalization; scalar line derivative drops from normalized graph. At second weak gauge order, direct graph M2 contains eight terms:
 N_m2−N_m1 B1−N_m0 B2+N_m0 B1²−N2 B_m0+N1 B1 B_m0−N1 B_m1+N1 B_m0 B1.

## 2. Exact external soft p=0 reduction for nonzero internal gauge momentum
External q=t e_μ, t→0; internal coarse p≠0. In flat map, δK_map^0(q)=O(1) (principal weight derivative O(q) times K~1/q, high aliases regular), N_m0=O(q²), B_m0=O(q). Raw K2 can have two external poles, so N2=O(1), B2=O(1/q). Mixed B1(q,p)=O(1/q), B1(p,q)=O(1). Thus the terms with flat map factor at the soft external end vanish. The directly marked N_m2 also vanishes for each fixed p≠0: if δS0 multiplies K_f2 with two external poles, its principal alias derivative O(q) removes one; δS1 times K_f1 can have only one soft pole since that gauge alias is nonzero modulo 2π; δS2 K_f0 at most one; δS1 K_f0 S1 regular or one. Each external graph projector vanishes once in q, hence N_m2=O(q). At p=0 this argument doesn't apply; see exact harmonic below. Actual analytic local transfer ensures combined continuity (no need integrate a termwise singular quotient).

The three surviving direct two-slot matrix products per nonzero p are
 M2(0,0;p)=−N_m1(0,p)B1(p,0)−N1(0,p)B_m1(p,0)+N1(0,p)B_m0(p)B1(p,0).
These are **direct P3**, not the full normalized Pole response of the marked source; map may have zero full amputated Pole by external-leg identity but nonzero direct M2.

## 3. Soft first-generation raw residues and signs
Use earlier R1soft(p)=lim q δK_c(q+p,q) for all 81 fine gauge aliases ell. In first smooth step, incoming principal spin k=0 only survives. R0=−2iL γ_μ, outgoing weight w(ell)=∏ B_L(ell_i)^4, M_ν(k,ell) pathmom along coordinate orders, dK_res=−D_f(ell)^−1 Γ δP_f(ell,0)_ν R0. Earlier
 R1_lν=[w dK_res+M_ν(0,ell)R0]/L³.
The marked map residue differentiates only w and M in the incoming spin variable, holding the gauge mode ell fixed, giving
 Rm_lν=[(∂_μw)dK_res+(∂_{kμ}M_ν)(0,ell)R0]Γ/L⁴.
At k=0 derivative of incoming even weight is zero. Exact ∂ pathmoment follows from product rule on before/after subsets. The factor (Aν−Zν)/(e^{iellν}−1) has derivative A′/den when μ=ν; if ellν=0 use 4 B_L''(0)/i = i(L²−1)/3. Other factors follow the same finite coordinate-order average. This avoids finite differences at external zero. Independent finite q check differentiates only weights/path moments by symmetric finite difference, holding K and dK exactly fixed.

Unmarked color-stripped K1 reverse derivative is Hermitian adjoint; map derivative has **minus adjoint** because Γ anticommutes K, so the marked full Dirac variation is Hermitian instead of anti-Hermitian, while omitted color generator remains anti-Hermitian. With Hp=iΓγ_μ/2=H'_0 and H=H(p):
 Nback=−Hp P_- R† P_+H,
 Nmback=+Hp P_- Rm† P_+H,
 Bfwd=H P_- R P_+ Hp,
 Bmfwd=H P_- Rm P_+Hp.
Flat map δK_m0(p)=L^-2 Σ_l 2 w_l w'_l K_f(k_l) Γ, Bm0=H P_- δK_m0 P_+H.
Insert the full conditional covariance C_id(aliases, directions) via earlier exact gauge quotient, no diagonal-only approximation. Stripped color product sums −C_A, so relative Fa=−T scalar of three terms computed as +C_A Σ Nmback Bfwd, +C_A Σ Nback Bmfwd, −C_A Σ Nback Bm0 Bfwd. The soft projector matrices are finite. Generic p=(.2,.3,.4,.5) gives respectively −.43194117,−.43194117,+.03435716, sum −.82952517609464. Off-axis residual .12254 per block not generally zero, so project then spatial orbit sum. Generic proper rotations up to 4.72e−16. Finite q=.01→.001→.0001 matrix terms converge respectively [−.43963608,−.43963608,.04103331], [−.43268302,−.43268302,.03501084], [−.43201507,−.43201507,.03442238]. Norm of t*raw finite map derivative−Rm1 decreases .02119,.002128,.0002129; direct reverse minus-adjoint check ≤3.34e−9 at smallest t, correct phase.

## 4. Exact harmonic p=0
At coarse p=0 only simultaneous spin pole from principal fine gauge alias; Qr high aliases vanish. Normalized harmonic covariance L²/κ gives per-direction coarse constant Cartan shift variance C_A/(κ V_c) in canonical color sum. At constant shifted momentum p′=q+L A, smooth box w=h_L^4=1−c |p′|²+O(p′⁴), c=(L²−1)/(6L²). Principal K_f/L~−2iγ·p′/|p′|². The fixed-column derivative gives δmap X=−4c p′_μ X+O(p′²), where X=P_- K P_+ and graph over minus Y=X^-1≈i P_+γ·p′P_-/2. Thus δmap Y=+4c p′_μ Y+O(p′³), and harmonic Gaussian second-order average at q=0 is +4c C_A/(κV_c) T_μ. Relative native Fa=−T_μ coefficient −4c C_A/(κV_c). In SU2,L3,κ1 unscaled harmonic block −32/27. This matches nonzero p→0 numeric map sums −1.18518453599 and −1.18518431833 at p=.001 along first and perpendicular axes. The harmonic is exact algebra of the ideal conditional, not nonperturbative toron integration.

## 5. Complete ideal first-step grid diagnostics
Relative Fa direct map P3, all nonzero momentum p, full 81 alias covariance and exact harmonic subtraction:
N=2 nonzero ~0, harmonic −.07407407407407407, total −.07407407407407407.
N=3 nonzero −.003036649216569897, harmonic −.01463191586648377, total −.01766856508305366.
N=4 nonzero −.008030145629333633, harmonic −.004629629629629629, total −.01265977525896326.
N=6 nonzero −.011572273251463287, harmonic −.0009144947416552355, total −.01248676799311852.
N=8 nonzero −.012317257044287204, harmonic −.00028935185185185184, total −.01260660889613906.
N=10 nonzero −.012763261926568794, harmonic −.0001185185185185185, total −.01288178044508731.
Every imaginary component ≤3e−19, independent orbit symmetry; no interval-certified stationary extrapolation. This directly disproves an automatic zero from wave/phase pole cancellation in a finite unmasked ideal primitive. Do not identify it with total accumulated marked endpoint, inherited W4 still contributes and support-aware projection is separate.

Reproducible code: prepend common helper preceding q=np.array([.02,..]) in np-axial-W4-second-generation-full-p-block-dec27.md and R1soft function from np-axial-W4-soft-residue-grid-and-Cauchy-dec27.md (same /tmp donor gamma helper). Below are exact soft formula, finite-q independent comparison, complete periodic grid. Floating arithmetic only.

```python

def weightprime(k,mu=0):
 return 4*B(k[:,mu],L)**3*Bprime(k[:,mu],L)*np.prod(B(k[:,[j for j in range(4) if j!=mu]],L)**4,axis=1)
def pathprime_atzero(ell,nu,mu=0):
 A=powB(ell,4);Ap=4*B(ell,L)**3*Bprime(ell,L)
 den=np.expm1(1j*ell[:,nu]);ok=abs(den)>1e-12
 fac=np.zeros(len(ell),complex);fac[ok]=(A[ok,nu]-1)/den[ok]
 if nu==mu:
  fp=np.zeros(len(ell),complex);fp[ok]=Ap[ok,nu]/den[ok];fp[~ok]=1j*(L**2-1)/3
 else:fp=np.zeros(len(ell),complex)
 out=np.zeros(len(ell),complex)
 for before,w in subs[nu]:
  prod=np.prod(A[:,before],axis=1)
  out+=w*fp*prod
  if mu in before:out+=w*fac*Ap[:,mu]*np.prod(A[:,[j for j in before if j!=mu]],axis=1)
 return out
def Rm1soft(p,mu=0):
 ell=alias(p);K,D,_,om,Eout=freek(ell);Ei=[PP,PM]
 wp=weightprime(ell,mu);R0=-2j*L*G[0]
 out=np.zeros((n,4,4,4),complex)
 for nu in range(4):
  theta=ell[:,nu]/2
  v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[:,nu,None,None]/2)
  dp=(Eout[0]@v@Ei[1]+Eout[1]@v@Ei[0])/(1+om[:,None,None])
  dK=-D@(Gam@dp)@R0
  mlp=pathprime_atzero(ell,nu,mu)
  out[:,nu]=(wp[:,None,None]*dK+mlp[:,None,None]*R0)@Gam/L**4
 return out.reshape(-1,4,4)
def Km0(p,mu=0):
 ks=alias(p);K,_,_,_,_=freek(ks);w=weights(ks);wp=weightprime(ks,mu)
 return np.sum((2*w*wp)[:,None,None]*K,axis=0)@Gam/L**2
Hp=1j*Gam@G[0]/2;T=PP@Hp@PM;Fa=-T
def mapblock(p):
 _,_,H=coarse(p);R=R1soft(p);Rm=Rm1soft(p)
 Nback=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 Nmback=Hp@PM@Rm.conj().transpose(0,2,1)@PP@H
 Bfwd=H@PM@R@PP@Hp
 Bmfwd=H@PM@Rm@PP@Hp
 Bm0=H@PM@Km0(p)@PP@H
 cov=gaugecov_alt(p)
 a=2*np.einsum('ji,iab,jbc->ac',cov,Nmback,Bfwd,optimize=True)
 b=2*np.einsum('ji,iab,jbc->ac',cov,Nback,Bmfwd,optimize=True)
 c=-2*np.einsum('ji,iab,bc,jcd->ad',cov,Nback,Bm0,Bfwd,optimize=True)
 return np.array([np.vdot(Fa,W)/np.vdot(Fa,Fa) for W in [a,b,c]]),np.linalg.norm(a+b+c-(np.vdot(Fa,a+b+c)/np.vdot(Fa,Fa))*Fa)
for p in [np.array([pi,0.,0.,0.]),np.array([0.,pi,0.,0.]),np.array([.2,.3,.4,.5]),np.array([1e-3,0.,0.,0.]),np.array([0.,1e-3,0.,0.])]:
 z,err=mapblock(p);print('map p',p,'blocks',z,'total',np.sum(z),'off',err,flush=True)

```

```python

def Km1(q,ell,delta=1e-5):
 k=alias(q);Ki,Di,_,om,Ei=freek(k)
 ko=k[None,:,:]+ell[:,None,:];flat=ko.reshape(-1,4)
 K,D,_,oo,Eo=freek(flat);n1,n2=ko.shape[:2]
 K=K.reshape(n1,n2,4,4);D=D.reshape(n1,n2,4,4);Eo=[x.reshape(n1,n2,4,4) for x in Eo];oo=oo.reshape(n1,n2)
 den=(om[None,:]+oo)[:,:,None,None];vshift=np.array([delta,0.,0.,0.])
 def vals(kx,kox):
  wi=weights(kx);wo=weights(kox.reshape(-1,4)).reshape(n1,n2)
  ms=[];rs=[]
  for nu in range(4):
   ms.append(pathmom_all(kx,ell,nu)*wi[None,:]);rs.append(-pathmom_var(kox,-ell,nu).conj()*wo)
  return wo*wi[None,:],np.array(ms),np.array(rs)
 ap,bp,cp=vals(k+vshift,ko+vshift);am,bm,cm=vals(k-vshift,ko-vshift)
 da=(ap-am)/(2*delta);db=(bp-bm)/(2*delta);dc=(cp-cm)/(2*delta)
 out=np.zeros((n1,4,4,4),complex)
 for nu in range(4):
  theta=k[None,:,nu]+ell[:,None,nu]/2
  v=Gam@(np.cos(theta)[:,:,None,None]*G[nu]-1j*np.sin(theta)[:,:,None,None]*I)*np.exp(-1j*ell[:,None,nu,None,None]/2)
  dp=(Eo[0]@v@Ei[1][None]+Eo[1]@v@Ei[0][None])/den
  dK=-D@(Gam@dp)@Di[None]
  out[:,nu]=np.sum(da[:,:,None,None]*dK+db[nu,:,:,None,None]*Ki[None]+dc[nu,:,:,None,None]*K,axis=1)@Gam/L**4
 return out.reshape(-1,4,4)
def mapblockfinite(p,t):
 q=np.array([t,0.,0.,0.]);qo=(q+p+pi)%(2*pi)-pi;ell=alias(p)
 _,_,H0=coarse(q);_,_,H=coarse(qo)
 _,Kf,_=Crows_fast(q,ell);_,Kb,_=Crows_fast(qo,-ell)
 Mf=Km1(q,ell);Mb=Km1(qo,-ell)
 Nback=(I-H0)@PM@Kb@PP@H;Nmback=(I-H0)@PM@Mb@PP@H
 Bfwd=H@PM@Kf@PP@H0;Bmfwd=H@PM@Mf@PP@H0;Bm0=H@PM@Km0(qo)@PP@H
 cov=gaugecov_alt(p)
 a=2*np.einsum('ji,iab,jbc->ac',cov,Nmback,Bfwd,optimize=True)
 b=2*np.einsum('ji,iab,jbc->ac',cov,Nback,Bmfwd,optimize=True)
 c=-2*np.einsum('ji,iab,bc,jcd->ad',cov,Nback,Bm0,Bfwd,optimize=True)
 return np.array([np.vdot(Fa,W)/np.vdot(Fa,Fa) for W in [a,b,c]]),np.linalg.norm(t*Mf-Rm1soft(p)),np.max(abs(Mb+Mf.conj().transpose(0,2,1)))
p=np.array([.2,.3,.4,.5])
print('soft analytic',mapblock(p)[0],flush=True)
for t in [.01,.001,.0001]:
 print('finite',t,mapblockfinite(p,t),flush=True)

```

```python

p=np.array([.2,.3,.4,.5]);z=mapblock(p)[0]
for R,U in rotations()[::5]:print('rotation map',np.max(abs(mapblock(R@p)[0]-z)),flush=True)
def mapgrid(N):
 seen=set();S=np.zeros(3,complex);high=0.;orbits=0
 for p0 in it.product(range(N),repeat=4):
  if p0 in seen:continue
  if not any(p0):seen.add(p0);continue
  orb={tuple((R@np.array(p0))%N) for R,U in rotations()}
  seen.update(orb);p=(2*pi*np.array(p0)/N+pi)%(2*pi)-pi
  z,err=mapblock(p);S+=len(orb)*z;high=max(high,err);orbits+=1
 harmonic=-4*(L**2-1)/(3*L**2*kap)
 print('MAP GRID',N,'terms',S/N**4,'nonzero',sum(S)/N**4,'harmonic',harmonic/N**4,'total',(sum(S)+harmonic)/N**4,'orbits',orbits,'off',high,flush=True)
for N in [2,3,4,6,8,10]:mapgrid(N)

```

## 6. Full one-step Pole-zero vs direct graph P3 (period-first order)
Exact normalized centered source substitution attaches the map defect to an external source leg for **arbitrary ket**, not only a pure projector. Bra is fixed by Chain, so no extra denominator derivative from the column. At weak order2, inherited W2/W4 source correction has at most two external inverse-Dirac poles (Pole §3); on the principal alias the flat centered smooth δS0 is O(q), removing one. For the primitive gauge part, δS0K2 has the same property (its remaining internal inverse pole integrable); δS1K1 has at most one external pole and one internal |k+q|^-1; δS2K0, δS1K0S1 and symmetric terms have at most one external pole. With bounded actual tree conditional covariance and analytic local kernels, double external amputation D on each side gives a quantity of order O(q) after integrating internal momenta. A finite periodic harmonic p=0 may have simultaneous external poles and cannot be discarded in direct graph P3. In the full Pole response its doubly amputated coefficient per harmonic block is bounded, and the volume factor N^-4 drives it to zero under the prescribed auxiliary-period-first soft limit of Pole §3. Thus full one-step ideal map Pole is zero in that order, while the evaluated direct P3 is not. This is not a proof of native actual accumulated source/placement equality.

## 7. Inherited W4 map term at the next transfer (exact formula and diagnostic)
The spin phase map gives two separate upper/lower substitution columns (Rectangular §1 final sentence permits this), S_a=e^{iaF_cΓ}S e^{-iaF_fΓ}. In its analytic parameter derivative the lower A_F changes by (0,−iδS u_-), upper A_G by (+iδS^T z_+,0). In Fourier both equal real momentum derivative of their smooth spin filter (δS=i∂S, δS^T=−i∂S†). Do not take complex conjugate of the parameter derivative on A_G. Use the actual augmented compression A and its two inverse rows K,T, and flat B=1 (Rectangular (3),(6),(7)). For the internal contraction M=K A_F:
 M'=K A'_F(1−M)−K A'_G T A_F.
Open end derivatives and baseline output graph derivative vanish when their final momentum is zero: all aliases have δS=0 there (principal even filter; nonprincipal order≥4 zeros). Hence inherited W2→2 map derivative has no direct P3 (the only two-letter nonzero term uses its open ends); W4→2 has only the changed internal pair contraction. This is an exact ideal centered-column statement, not a statement about short actual support masks.

For a primitive graph form ½E(C)^2 at the input, use transfer of (1+tC)Ψ_P, C²=0. Determinant λ'(0)/λ=Tr(MC) and output graph derivative E_p† C E_h, quadratic graph coefficient −E_p† C M C E_h, by expansion of the same augmented inverse. The two-slot part of T(½ E(C)^2) is therefore Tr(MC)E(E_p† C E_h)−E(E_p† C M C E_h). Color trace vanishes (C adjoint color generator, M color identity), also after differentiating map. At external q=0, direct P3 derivative of this two-slot output comes exactly from −E(E_p† C M' C E_h); four-slot part cannot contribute direct P3. Applies to every inherited graph age by the exact four-open transport of the primitive square, with its own original gauge covariance and β ratios. For the first inherited age at the second ideal step it is a direct convergent integral. General unmarked stationary W4 gives exactly the same linear functional summed over ages, with geometric CL^-2 tail.

Explicit diagonal contraction derivative for internal fine momentum p1, coarse p2=L p1 mod 2π, both punctured. Let X_l=P_-K_f(k_l)P_+, fine aliases k_l=(p2+2πl)/L, s_l=w_l/√L, s'_l=(∂_k w_l)/(L√L), X_c=Σ s_l² X_l. Define B0=X_c†(I+X_c X_c†)^−1 and X_c'^S=2Σ s_l s'_l X_l. To derive, occupied fine inclusion I_l=P_++X_l, complementary quotient J_l=P_-−X_l. In augmented graph coordinates A=(I,−S_+^T X_c†; S_- X_f,I). Solve for upper fine coordinate on input A_F x; M=I_f(P_+ + S_+^T X_c†(1+S_- X_f S_+^T X_c†)^−1 S_- J_f). Differentiate at S_±=s, both derivatives s'. This gives exact diagonal alias block
 M'_{ll}=(P_++X_l)[2s_l s'_l B0−s_l² B0 X_c'^S B0](P_-−X_l).
The diagonal suffices for a primitive inherited W4 square because its gauge covariance forces internal fine momenta equal; all its distinct gauge aliases remain in the covariance. This representation punctures p2=0 if plus graph singular; actual augmented inverse is analytic and δS=0 there, so M'=0 exactly. Direct numerical check against independent dense 164×164 augmented inverse finite differences at p2=(.6,.9,1.2,1.5) gives principal max/Frobenius difference 3.0851e−11, other tested aliases ≤1.326e−12, for step 10^-5. At external zero q2, only principal fine spin alias, each free open end √L (solve A at H=PM), giving product L. With omitted color −C_A and graph minus, direct inherited map coefficient is +C_A L Σ p1 covariance C_back M'_{ll} C_fwd, projected relative Fa. Previous first-level C1soft supplies these exact graphs and root gauge covariance. No independent spin/charge normalization chosen.

Finite first-inherited age at second step with coarse grid N, fine internal grid L N:
 N=2: 8.67e−19 (exact corners yield zero); N=3: −.0001499197669886416; N=4: −.00031470041083654155. Generic rotations agree <8.3e−17. Internal harmonic zero since δS at p2=0 vanishes. These are per-step unmasked forcing, not a cumulative source-current endpoint.

The second primitive direct map follows R2soft of previous stationary gauge+spin row note, differentiating only current spin transport. For incoming stationary first-level raw residue R1stat(ell), R2pre=L^-2(w R1stat+M R0), Rm2pre=L^-3(w'R1stat+M'R0)Γ. Bm0 uses coarse1 centered K in the same derivative weight formula. Same three signed terms and universal exact harmonic −32/(27N^4), with conditional second covariance from actual first stationary gauge Schur. Complete second primitive totals N2 −.07407407407407407, N3 −.01572265731526263, N4 −.008882171130693528. Nonzero modes ~0, −.0010907414487788655, −.004252541501063899 respectively. Adding inherited first-generation age gives complete second per-step map forcing totals N2 −.07407407407407407, N3 −.01587257708225127, N4 −.00919687154153007 (incoming W2 direct derivative zero). All are finite ideal diagnostics with actual first stationary linear gauge/projector response, not full stationary native marked normalization. A full stationary map forcing exists by the same local analytic curvature row and four-open age contraction, and must enter the normalized marked affine recurrence rather than be added repeatedly to the initial score or treated as physical κ.

**Units throughout numeric tables:** color generator ad(iσ_a/2), C_A=2, unit classical conditional Hess K, so per canonical g² (same prior W4 calculation). Donor orthonormal Lie metric −½Tr(XY) has basis iσ_a and quadratic Casimir8 in these coordinates; the β^-1 coefficient uses ×4 under same classical stiffness (g²=4/β at leading). None of these finite diagnostic numbers are claimed as the final physical NLO coefficient.

Code: append to the same helper/R1soft/map routines in §5. Inherited-age transfer:
```python

from functools import lru_cache
@lru_cache(maxsize=None)
def Mpdiag_all(p2k):
 p2=np.array(p2k);ell=alias(p2);z=np.zeros((n,4,4),complex)
 if np.linalg.norm(p2)<1e-12:return z
 X=np.array([PM@coarse(k)[0]@PP for k in ell]);w=weights(ell);wp=weightprime(ell);ss=w/np.sqrt(L);sp=wp/(L*np.sqrt(L))
 Xc=np.sum(ss[:,None,None]**2*X,axis=0);XcS=np.sum((2*ss*sp)[:,None,None]*X,axis=0)
 Xc2=PM@coarse2(p2)[0]@PP
 assert np.max(abs(Xc-Xc2))<2e-8
 B0=Xc.conj().T@np.linalg.inv(I+Xc@Xc.conj().T)
 Bd=(2*ss*sp)[:,None,None]*B0-ss[:,None,None]**2*(B0@XcS@B0)
 return (PP+X)@Bd@(PM-X)
def Mpdiag(p):
 p2=(L*p+pi)%(2*pi)-pi
 # rounded key for reuse same periodic mesh
 p2k=tuple(np.round(p2,12));l=int(np.argmin(np.linalg.norm((alias(p2)-p+pi)%(2*pi)-pi,axis=1)))
 assert np.linalg.norm((alias(p2)[l]-p+pi)%(2*pi)-pi)<1e-10
 return Mpdiag_all(p2k)[l]
def map_inherit_block(p):
 M=Mpdiag(p)
 if np.linalg.norm(M)<1e-30:return 0j
 _,_,H=coarse(p);R=R1soft(p)
 f=(I-H)@PM@R@PP@Hp;b=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 cov=gaugecov_alt(p)
 z=2*L*np.einsum('ji,iab,bc,jcd->ad',cov,b,M,f,optimize=True)
 return np.vdot(Fa,z)/np.vdot(Fa,Fa)
for p in [np.array([.2,.3,.4,.5]),np.array([.3,0,0,0]),np.array([pi/3,0,0,0]),np.array([2*pi/3,0,0,0])]:
 print('inherit p',p,map_inherit_block(p),np.linalg.norm(Mpdiag(p)),flush=True)
p=np.array([.2,.3,.4,.5]);z=map_inherit_block(p)
for R,U in rotations()[::5]:print('inherit rot',abs(map_inherit_block(R@p)-z),flush=True)
def grid(N): # N coarse second grid, internal first grid size L*N
 n1=L*N;S=0j;seen=set();nr=0
 for p0 in it.product(range(n1),repeat=4):
  if not any(p0) or p0 in seen:continue
  orb={tuple((R@np.array(p0))%n1) for R,U in rotations()}
  seen.update(orb);p=(2*pi*np.array(p0)/n1+pi)%(2*pi)-pi
  S+=len(orb)*map_inherit_block(p);nr+=1
 print('INHERIT MAP GRID',N,n1,S/n1**4,'orbits',nr,flush=True)
for N in [2,3,4]:grid(N)

```
Second primitive (with earlier A1fast positive Schur replacement before this code):
```python

A1=A1fast
def Rboth2(p):
 ls=alias(p);w=weights(ls);wp=weightprime(ls);R0=-2j*G[0]
 out=np.zeros((n,4,4,4),complex);mout=out.copy()
 for i,ell in enumerate(ls):
  A,K=A1(ell);R=np.einsum('aij,av->vij', R1soft(ell),A)
  for nu in range(4):
   ml=pathmom(np.zeros((1,4)),ell,nu)[0];mlp=pathprime_atzero(ell[None],nu)[0]
   out[i,nu]=(w[i]*R[nu]+ml*R0)/L**2
   mout[i,nu]=(wp[i]*R[nu]+mlp*R0)@Gam/L**3
 return out.reshape(-1,4,4),mout.reshape(-1,4,4)
def Km02(p):
 ks=alias(p);K=np.array([coarse(k)[0] for k in ks]);w=weights(ks);wp=weightprime(ks)
 return np.sum((2*w*wp)[:,None,None]*K,axis=0)@Gam/L**2
def mapblock2(p):
 _,_,H=coarse2(p);R,Rm=Rboth2(p)
 Nback=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 Nmback=Hp@PM@Rm.conj().transpose(0,2,1)@PP@H
 Bfwd=H@PM@R@PP@Hp;Bmfwd=H@PM@Rm@PP@Hp
 Bm0=H@PM@Km02(p)@PP@H
 cov=second_cov(p)
 a=2*np.einsum('ji,iab,jbc->ac',cov,Nmback,Bfwd,optimize=True)
 b=2*np.einsum('ji,iab,jbc->ac',cov,Nback,Bmfwd,optimize=True)
 c=-2*np.einsum('ji,iab,bc,jcd->ad',cov,Nback,Bm0,Bfwd,optimize=True)
 return np.array([np.vdot(Fa,W)/np.vdot(Fa,Fa) for W in [a,b,c]])
def grid2(N):
 seen=set();S=np.zeros(3,complex);nr=0
 for p0 in it.product(range(N),repeat=4):
  if not any(p0) or p0 in seen:continue
  orb={tuple((R@np.array(p0))%N) for R,U in rotations()};seen.update(orb)
  p=(2*pi*np.array(p0)/N+pi)%(2*pi)-pi;S+=len(orb)*mapblock2(p);nr+=1
 harmonic=-4*(L**2-1)/(3*L**2*kap)
 print('MAP SECOND GRID',N,'terms',S/N**4,'nonzero',sum(S)/N**4,'harmonic',harmonic/N**4,'total',(sum(S)+harmonic)/N**4,'orbits',nr,flush=True)
for N in [2,3,4]:grid2(N)

```

## 8. Actual ideal source normalization recurrence and leading shape
Let P_j denote the unit phase connected axial mark on the same ideal unmarked ket e^{W_j}, h_j=ℓ3(P_j), and U_j the *Loop full-P3-normalized ideal marked source*, ℓ3(U_j)=1. Here ℓ3 is full constant axial reading (not actual short masked read). Let Z_j=U_j−P_j/h_j, ℓ3(Z_j)=0. Denote by L_j the actual ideal linearized marked transfer on the normalized ket, before the P3 source division (all internal pairs, unmarked wave and gauge derivatives, marked child factor). The exact phase source map identity gives L_j P_{j+1}=P_j+M_j, where M_j the transfer-map defect including its primitive, inherited and leading regular shape. Let m_j=ℓ3 M_j. For ideal source factor λ_j^id=ℓ3 L_j U_{j+1} the following is algebraic:

 λ_j^id=(h_j+m_j)/h_{j+1}+ℓ3(L_j Z_{j+1}),
 Z_j=(λ_j^id)^-1 Π_j^phase[M_j/h_{j+1}+L_j Z_{j+1}],
 Π_j^phase X=X−(P_j/h_j)ℓ3 X.

This is not the physical placement λ. At flat free, h0=1 and m0=0; leading Z0 is pure two-slot, zero constant, and free T22 preserves zero read on that space. Its transfer contraction C/L plus M0 forcing gives actual leading shape. The first weak coefficient α_j (the Loop ideal factor) contains, with the appropriate β ratios,
 α_j^{(1)} = h_{1,j}−h_{1,j+1} + m_{1,j} + ℓ3(L_{1,j} Z_{0,j+1}) + ℓ3(T_{24,j} Z_{1,4,j+1}).
The last term is necessary: weak-order Z1 includes four slots, whose internal contraction may make a two-slot direct read even though Z1 has zero P3. Only its two-slot part has free zero-read preservation. No assertion that map forcing m1 alone is the source normalization. In admitted ideal stationary limit, β α→0 by Running(11), using convergence of β P_loc^a and J^a, bounded β increments. Hence stationary constraint m1*+ℓ3(L1* Z0*)+ℓ3(T24* Z1,4*)=0. Nonzero primitive/inherited map forcing must be compensated in complete source recurrence by the leading shape and weak four-slot mark. This is a useful signed consistency test of any numerical complete model, not a physical NLO result. The solution Z1 of the zero-read recurrence and its Pole scalar still determine actual ideal p_a.

### Exact leading flat shape without iterating arbitrary source arrays
Bands smooth width M uses θ_M=1/M, tree axial insertion has native a→a/M in accumulated scaling. At flat centered source, exact free two-source transfer therefore gives K_M(p)=M^-1 Σ_r h_M(q_r)^8 K_bare(q_r), K_M,a(p)=M^-2 Σ_r h_M(q_r)^8 K_bare,a(q_r). Running(8) gives K_bare,a=−(∂K_bare)Γ+O(|q|^-1), with K_bare≈−2iγ·q/|q|². For u=p+2πr set k(u)=−2iγ·u/|u|² and w(u)=∏sinc(u_i/2)^4. At real punctured p, dominated alias convergence (Bands sine estimates and stronger j=4 decay) gives
 K_*(p)=Σ_r w(u)^2 k(u),
 native K_{*,a}(p)=−Σ_r w(u)^2 (∂_μ k(u))Γ.
Unit phase tangent is −∂_μK_*(p)Γ. Thus centered two-source response of the exact leading Z0 difference is
 Z_{0,K}(p)=Σ_r ∂_μ(w(u)^2) k(u) Γ.
The principal term at p→0 has raw O(1), incoming/outgoing graph factors O(p), so direct P3 zero; complete analytic graph shape follows from centered transfer or Tree finite-age convergence. Bare axial insertion can differ from actual local phase flux at hard momentum, but its O(|q|^-1) difference vanishes under the accumulated M^-2 scale, so this limit is independent of that remote leading shape. This explicitly determines the leading *flat* stationary correction. It does not supply L1 Z0: actual gauge derivatives and marked pole/placement terms still require the same stationary source recursion. No inferred vanishing from the leading centered formula.
