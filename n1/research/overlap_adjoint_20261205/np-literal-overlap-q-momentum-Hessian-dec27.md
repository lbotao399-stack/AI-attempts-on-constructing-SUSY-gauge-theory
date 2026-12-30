# Exact momentum-space Hessian of the literal overlap index density, and normalized soft reading
OpenAI Codex GPT-6 /root/947_breaking_local under Li Botao, Dec 27 UTC. Research-only. Exact finite sign calculus around flat gauge links, classical low-momentum coefficient and numerical diagnostics; no interacting marked RG matching or nonperturbative supersymmetry correction claimed.

## 1. Literal source conventions and Fourier vertices
Donor yang-mills-group/OpenAI-chiral-20261115 @986dd35e0c0c930b90b0cd5886fb066ff7126be0: YM/CF/Lattice/Cliff.lean blob aaea3fc5d8732937cb78b2bf3ab4575ca3fae30d proves grading_rule Γ=γ1γ2γ3γ4; YM/CF/Operator/Gap.lean blob db71bd3e8cf38dc64154e75552717e434acbc64d gives H0=−1+Σ(lap+γ diff); YM/CF/Lattice/Overlap.lean blob 87963f7dd352d0ef4ef29b075298251b2d95ad86 defines D=(I+Γ sign H)/2. The old measure_and_chiral.md 1fd51842e3580d4434ec28a75565c891257b1d13 §1 uses these exact conventions. Orient ε1234=+1 and use all four AP spin signs, periodic gauge links. For the flat background, internal momentum k has components 2π(n+1/2)/Nμ and gauge external momenta p,k' are periodic reciprocal lattice modes. Define
  H(k)=Γ[b(k)+iΣγ_μ sin k_μ],  b=3−Σcos k_μ,
  ω_k²=b²+Σ sin²k_μ,   E_r(k)=(I+r H(k)/ω_k)/2, r=±1.
The color part of H is I_3. Define B_a=ad(iσ_a/2), real skew matrix with tr_ad B_a B_b=−2δ_ab. Vary represented link as exp(s B_a e^{ip·(z+e_μ/2)}); use complexified Taylor coefficients of the real Lie-algebra field, not a new nonunitary gauge law. For incoming fermion momentum k, outgoing k+p the exact first derivative of H is
  V_μ(k,p)⊗B_a,
  V_μ(k,p)=Γ[γ_μ cos(k_μ+p_μ/2)−i sin(k_μ+p_μ/2) I].
Indeed forward hop coefficient Γ(γ_μ−I)/2 times exp(i kμ+i pμ/2), backward inverse-link derivative −Γ(−γ_μ−I)/2 times exp(−i kμ−i pμ/2). For two link perturbations in different directions μ≠ν, H has no mixed derivative. For same direction and same link, H12 vertex is Γ[iγ_μ sin(kμ+(p+q)μ/2)−cos(kμ+(p+q)μ/2)I]⊗(B_a B_b+B_b B_a)/2. See §3 why its trace contribution vanishes.

## 2. Exact finite Hessian
Write f(z)=sign z on real nonzero spectra, analytically extended to constants on disjoint neighborhoods of positive/negative spectrum. On the common gapped domain the holomorphic functional calculus gives
  D²f(H)[A,B]=Σ_{i,j,k} f[λ_i,λ_j,λ_k](E_i A E_j B E_k+E_i B E_j A E_k).
This follows by differentiating the contour resolvent twice (including repeated arguments, interpreted by the residue derivative). Divided differences are symmetric. For all three eigenvalues same sign, f[λ_i,λ_j,λ_k]=0. Otherwise let λ_m be the lone opposite-sign one, others λ_u,λ_v have equal sign. Then
  f[λ_i,λ_j,λ_k]=2 sign(λ_m)/[(λ_m−λ_u)(λ_m−λ_v)].
No denominator near equal same-sign eigenvalues; uniform gap handles all terms.

Let q_x=tr_sc Γ(1−D)_xx=−tr_sc sign H_xx/2. Its mixed Taylor derivative in the two link waves (p,μ,a), (q,ν,b) has plane-wave factor exp(i(p+q)·x), coefficient
  Q_{μν}^{ab}(p,q)=δ_ab (1/V)Σ_k [ T(k;p,q;μ,ν)+T(k;q,p;ν,μ) ],
  T=Σ_{r,s,t=±} f[r ω_{k+p+q},s ω_{k+q},t ω_k]
      tr_spin[E_r(k+p+q) V_μ(k+q,p) E_s(k+q) V_ν(k,q) E_t(k)].
The factor is −1/2 times tr B_a B_b=+δ_ab. Fourier diagonal entry has one 1/V, not two; each external shift contributes its exact one momentum selection. This is the mixed derivative coefficient (s t), no extra 1/2. Both ordered matrices are essential. In infinite volume replace 1/V sum by normalized ∫_{[-π,π]^4}d⁴k/(2π)^4. The exact all-axis AP finite grid is used for allowed p,q. Quadrature evaluating arbitrary small nonreciprocal p,q approximates only the infinite BZ formula.

## 3. Same-direction second-link contact
In equal directions one adds Df(H)[H12] formally. Its spin trace vanishes identically: first divided difference zero for equal signs and 2/(ω_o+ω_i) for either opposite-sign pair. Summing the two pairs gives (I term − S_o V12 S_i term)/2, where S=H/ω. Trace V12=0 since Γ times ≤1 gamma. Trace S_o V12 S_i contains exactly one Γ after shuffling and ≤3 gammas, hence zero. Thus the displayed ordered Hessian formula also holds for equal directions (the explicit checked numerics use μ≠ν). This argument is for the coincident site trace, not vanishing of full second derivative operator.

## 4. Analytic soft calibration and exact sign
The previous smooth-local proof obtains q_x=a⁴ c ε tr_ad F F+O(a⁵) via radial chart, locality, absence of constant/linear reading, and unique invariant quadratic pseudoscalar. The donor smooth_index_bridge.md c8f58df9632f992f9c1404a3302be2ca14ce7ca6 matches the integrated smooth index. Its sign can now be pinned without a convention guess. For D_c=γ_μ∇_μ antihermitian with antihermitian gauge curvature, grading Γ=γ1γ2γ3γ4, D_c²=∇²+(1/2)γ_μγ_ν Fμν. In the graded heat trace (4πt)^−2, the quadratic curvature term is t²/8 tr_spin Γγμγνγργσ = t²/2 ε; terms with fewer gamma matrices vanish, as does curvature of flat spin line. Hence this grading index density is **+ ε tr_ad Fμν Fρσ/(32π²)**. It is the opposite chirality sign from the mathematical convention choosing −Γ and ch₂=−tr F∧F/(8π²). This is consistent with donor Γ fixed, not a sign flip of q_x.

For μ=2,ν=4 and soft p=(δ,0,0,0),q=(0,0,δ,0), F12=iδ B_a,F34=iδ B_b. In ε tr F F, the mixed terms sum to 8(iδ)^2 tr B_a B_b=16δ²δ_ab. Therefore exact Hessian low Taylor coefficient is
  Q_{24}^{aa}(δ e1, δ e3) / δ² → +1/(2π²)=0.0506605918211689...
The reference smooth theorem identifies this coefficient analytically. Numerical quadrature is an independent finite diagnostic, not the reason the continuum coefficient is exact. More generally Q leading is antisymmetric ε contracted with two momenta and field indices, with sign given by the above explicit component. Additive gauge Ward follows from exact local gauge invariance plus zero first derivative: Σ_μ 2i sin(pμ/2) Qμν=0 and similarly q. Index invariance on the small connected link chart around identity separately gives Q(p,−p)=0 for allowed modes. Exponential anchored second derivative yields analytic multiplier and uniform O(|p||q|(|p|+|q|)) remainder to leading tensor, independent of finite-period wrapping correction. These are exact bare free-reader statements.

## 5. Numerical verification
Self-contained check_overlap_q_hessian.py, Git blob 7a7565476dbcecf185f4808a290a47db4522b5aa, SHA256 b7cc719ee3565bad4549e8de01c3248a235de88d3f20f63941e1a300b85dec22, computes exact finite matrix spectral projectors and above normalized BZ sums, floating-point. OPENBLAS_NUM_THREADS=1 python3 -u -I -B -W error check_overlap_q_hessian.py completes:
  Grid8 δ=.08 Q/δ²=.047951798624794456;
  Grid12 .08 .050294809394892705;
  Grid16 .08 .050444356663561674;
  Grid24 .08 .05045373944857075, .04 .05060874031681592, .02 .05064759049238149;
  Grid32 .08 .050453770238884796, .04 .05060877922566925, .02 .050647631838078064.
Grid32 relative deviations −.0040824944, −.00102273964, −.000255819812 are consistent with O(δ²) for these symmetric profiles; no extrapolated fit is used as proof. All imaginary residues near machine noise.
At exact allowed 4^4 AP modes p=πe1/2,q=πe3/2, H=.017893070428333796, exchange error zero, both longitudinal and total-index-zero residuals <7×10⁻19.

Independent check_overlap_q_hessian_partial_dense.py blob b9773ae81393534eeebcbd266fcd3ec1f61b0e0f SHA256 852df208f987970b2511ef40e577347e81827ebfd14d9778db25865d5f709420 diagonalizes actual finite H on the Cartan background with real cos p·x,cos q·x in links 2,4, exact partial Fourier on translation-invariant coordinates and three color charges. This uses no perturbative Hessian or divided-difference projection. Spin H partitions into 64×64 matrices, all AP seams retained, density from literal negative projector. At 4^4 allowed mode the mixed finite difference gives:
  h=.01 .01789359349413, error5.23e−7;
  .005 .01789320115853 error1.30e−7;
  .0025 .01789310372757 error3.33e−8;
  .00125 .01789307713551 error6.71e−9.
The cos Fourier coefficient is 1/4 and cancels the 4 in the mixed central difference, exact convention in code. Reproducible nonzero finite diagnostic, not simply a zero signal. Independent model-family review pending.

## 6. Physical meaning
This proves the actual bare UV index density's leading gauge quadratic reading, normalized against literal overlap and actual gamma convention, with exact Ward identities and an analytically controlled classical soft limit. It does not fix the interacting physical gauge operator normalization, the independent axial current mixing with ∂R, the marked residual under the common rough measure, or r/κ. These require the normalized marked transfer on the physical trajectory and source matching. In particular an exact index anomaly and correct normalized soft bare Hessian do not establish that the physical curvature-square SUSY action is one-loop exact or not.
