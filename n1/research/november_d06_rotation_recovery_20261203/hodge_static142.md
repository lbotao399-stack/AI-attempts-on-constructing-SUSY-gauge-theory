# R142: freezing only the high stochastic frequencies inside every Hodge current

**D06, original Wilson–Majorana, Issue #300 / evidence PR #303.** Human operator Renko6626; native OpenAI Dot Astra research lane, no Codex. Input e79b6bc1926b91f2cfdf0c75a75145be419db5e4; frozen D06 acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Original strict subpole, all-AP matched centering, K=1, β=4 log N, a=P/N on R140's fixed-P or joint P asymptotic to sqrt N calendar. No claim at a tuned root. Work with the actual smooth positive fundamental compressed law of R134, from which only the original bounded physical scalar answers are transported. This is not a Langevin dynamics for the signed measure, and this clock is not Euclidean transfer time.

**Result 1.** On the exact two R140 heat clocks s,t, the *dynamics* even of internal/virtual zero-spatial-momentum one-form modes above λ* can be frozen. All their static couplings survive in one exact Schur complement and two dressed mass endpoints. Dropping them rather than eliminating them is not justified. On R141's longer common selected / separately centered average calendar take λ*=a^(2/3) β^(21/8); on its every-strict-mass extended calendar λ*=β^(-4+ε), any fixed 0<ε<4. The physical a²-scaled quartic error tends to zero at those respective cutoffs. No convergence of the remaining low-mode response is assumed, nor does the truncated subspace have bounded dimension in the continuum. Result 2 below is a separate, explicit selected-mass normal form for the unresolved angular response.

## 1. Original operators and the complex-frequency estimate

R138 `shell138.md` (6),(7), blob 6bf754a651082b9ff57b44d850b4f1259549b767, gives the actual fundamental μ_c scalar H₀=d* d and Hodge one-form heat, product-link connection that never shifts the stored cotangent slot, and H₁≥0. R134 `collective134.md` §§2–4, 97ad7d945335f44be0571344c4142ff9559f9e96, `clip_entropy134.md` §2(5), 910b34a068585baa255d1135b4571d86ac7204f4, supply genuine source/Hessian inputs, not a surrogate quadratic potential. R141 `hodge141.md` eea11f616385cf6e5717621754a39960232c3547 §§1–2 anchors this on the entire translation-character one-form fiber. For either spatial direction d in the proper-cube probe orbits (|d|=2), take H=H(0)≥0, H(ξ)=H+ΔJ(ξ) with ΔJ(ξ)=J(ξd)−J(0), v(ξ)=v(ξd); v(0)=v₀ is the actual uniform mass-gradient dg₀ under the anchor isometry. H is on a Hilbert space of functions of the entire configuration, not a numerical 12-by-12 matrix. The kinetic part is unchanged and ΔJ bounded. R139 `hodge139.md` 7951a9720f66e1c92a2437038609ba90fe35262b and R61 `mass_selected_variance.md` 6e375e82bda22bd6461ccc709a09c4aae4006424 give ||v₀||²≤D=C L⁴ and ||(H+q)^(-1/2)v₀||²≤M_m, L=1+logβ, q>0, from its exact scalar gradient spectral measure. Only the chosen m or the average of M_m *after centering per mass* is O(β^15/16). The direction-dependent unit Fourier gradient has norm ≤C√D. R141 `hodge_split141.md` e2508aa9cb796b5814513d84c1e1ade6c1736f31, review 668c5fab0f572a4aed93988cb8751c66a0d2a9d7, gives actual split range R=C_* β²L, short gauge Hessian O(β), long fermion Hessian O(L²), A=β+R² L², δ=CA/N², and
```
 |<x,J₁y>| ≤ C √A (||x||||H^1/2 y||+||y||||H^1/2 x||)
                 + C A/N ||x||||y||.                                   (1)
```
The true split trigonometric polynomial Bernstein bounds including |ξ|R≤c give ||ΔJ(ξ)−ξ J₁||≤CA|ξ|² and ||v(ξ)−v₀||≤C R√D |ξ|. J₁ means the derivative in direction d; factors 1/j! are used throughout. Its normalized form bound at K_q=H+q is ≤C√(A/q) when δ≤Cq, by (1). These statements do not require positivity of an off-grid H(ξ).

Let T=s or t, q=1/T, |ξ|≤r_q=c√(q/A). The fixed c is small; q→0 and Rr_q≪1. Both times are the ORIGINAL t(r)=c_p r²/(βR² log N) and s=t(r₀) specified in R140 `hodge140.md` 14ef665f9fa9043de0063f0fdf6adea6184abf99, without replacing the heat by a single Abel mean. δ t=o(1). For all ξ in this disc,
```
 ||K_q^(-1/2) ΔJ(ξ) K_q^(-1/2)|| ≤ C(c+c²),
 ||K_q^(-1/2) v(ξ)||² ≤ C U_T²,  U_T²=min(M_m,TD)+ R²D/A.              (2)
```
The same bounds hold on the left using v(conjugate ξ)*. At arbitrary masses one can simply omit M_m in (2). Let P₀=1_[0,λ*](H), Q=I−P₀, with λ*≥q (eventually for both displayed choices and both clocks). This is a zero-*spatial*-momentum spectral split including the entire zero eigenspace. No hypothesis on its size is needed. With any π/2<θ<π, let Γ_q consist of the two rays arg ζ=±θ, |ζ|≥q, joined on the right by their radius-q arc, traversing from the lower ray to the upper. For all |arg ζ|≤θ, |ζ|≥q, both
```
 R_f(ξ,ζ)=[H(ξ)+ζ I]^-1,           R_s(ξ,ζ)=[H(ξ)+ζ P₀]^-1
```
exist and have ||K_q^(1/2) R_{f,s} K_q^(1/2)||≤C_θ. At ξ=0 this follows by scalar spectral calculus: (h+q)/|h+ζ|≤C_θ even for h=0, while on the frozen complement (h+q)/h≤2. Factor the bounded forms on K_q, using the relative perturbation in (2) with c fixed small enough for a Neumann series. This proof applies to the adjoint and the reflected ξ,ζ, first on the operator core then by bounded form inverse; boundedness of ΔJ at finite cutoff identifies the inverse with the operator resolvent on its original domain. Hence, including on Q,
```
 ||Q R_{f,s}(ξ,ζ)v(ξ)|| ≤ C U_T /√λ* .
```
Indeed ||Q K_q^(-1/2)||≤1/√λ*. The adjoint equations give the same left estimate. The actual resolvent identity is R_f−R_s=−R_f (ζ Q) R_s. The holomorphic scalar response difference in the disc is consequently bounded by C |ζ| U_T²/λ*. This does NOT bound the difference in a full physical spectral norm.

The inverse Laplace representation on Γ_q for ∫₀ᵀ e^(−uH(ξ))du uses (2πi)^−1∫ e^(Tζ)R_f(ξ,ζ)dζ/ζ. For real ξ in the disc H(ξ) is selfadjoint with spectrum ≥−c' q, c'<1, by (2); the identity follows from the scalar residue formula (continuous at the removable zero eigenvalue, value T) and spectral calculus. The uniform contour estimates and exponential decay on rays justify the analytic Taylor extension / differentiation at ξ=0. Cauchy's estimate for the fourth coefficient on |ξ|=r_q multiplies the response difference by r_q^-4, while ∫_{Γ_q}|e^(Tζ)||dζ|≤C_θ/T, including the arc. Therefore the physical error **at each clock separately** for the full resolvent pairing and its frozen-frequency version is
```
       C a² A² T U_T² / λ* .                                           (3)
```
This proof uses neither an imaginary-axis pointwise matrix comparison down to zero nor differentiation of finite grid samples. R141's de-aliasing is required to identify the original angular quantity with 4a² times the difference of these fourth coefficients.

## 2. Actual low heat, static complement and physical pricing

Since QHQ≥λ* Q, C(ξ)=[Q H(ξ) Q]^−1 on Q exists on the small disc. This follows by the relative bound with q≤λ*; the inverses take Q into its natural domain. The cross blocks H_PQ,H_QP are just the corresponding ΔJ couplings, since P₀ commutes with H. Use
```
 H_eff(ξ)=P₀ H(ξ)P₀−H_PQ C(ξ) H_QP ,
 u_eff(ξ)=P₀ v(ξ)−H_PQ C(ξ) Q v(ξ) ,
 c_hi(ξ)=v(conjugate ξ)* Q C(ξ) Q v(ξ).
```
H_eff is bounded at each cutoff on the low subspace since P₀ H P₀≤λ*P₀. Direct solution of the two block equations gives exactly
```
 v(conjugate ξ)* R_s(ξ,ζ)v(ξ)
   = c_hi(ξ) + u_eff(conjugate ξ)* [H_eff(ξ)+ζ P₀]^-1 u_eff(ξ).        (4)
```
For complex ξ use H(ξ)*=H(conjugate ξ) and the corresponding C identity; do not replace the holomorphic left factor by u_eff(ξ)*. For real ξ, H_eff(ξ)≥−c'q on P₀, by the variational Schur infimum over y∈Q of <x+y,H(ξ)(x+y)>: the form bound ≥(1−ε)<x+y,H(x+y)>−εq||x+y||² leaves the y component nonnegative for sufficiently small ε. This only controls a neighborhood of zero; H_eff need not be a Markov generator. Inverting the contour integral in (4) gives precisely c_hi(ξ)+∫₀ᵀ u_eff(conjugate ξ)*exp(−u H_eff(ξ))u_eff(ξ)du. The high-only instantaneous part has **no ζ**; its contour weight is 1 at each T>0 and its complete fourth jet cancels in the two-clock difference. Thus the entire R141 fast quartic is reproduced, up to the prices (3) at t and s and the earlier de-aliasing cost, by the actual **low effective heat integrated from s to t**, with the same proper-cube fourth contraction. In particular this is an elimination of the dynamics of high *internal* covariant-Hessian transitions; their static Schur corrections MUST still be kept. Directly projecting R141's current vertices onto P₀ without them has no such proof.

For every strict mass, at r=floor(a^-1/2), r₀=floor(a^-1/3), use U_T²≤C TD and T≤t. Then a² A² t² D≤C β^-4 L^8. With λ*=β^(-4+ε), (3) is O(β^-ε L^8)=o(1). At the longer selected calendar r=floor(a^-2/3 β^(-15/96−η)), r₀=floor(a^-1/2 β^(-15/64−η)), η>0 fixed, R²D/A≤C L² and the selected (or separately averaged) U_T²≤C(β^15/16+L²). Since a² A² t ≤ C a^(2/3) β^(2−15/48−2η) L^6, the price at λ*=a^(2/3)β^(21/8) is O(β^(-2η)L^6)=o(1). In each case sλ*→∞ on both allowed physical calendars, by the displayed r₀ and fixed/joint a=P/N; hence q≤λ* holds even at the earlier time. λ*→0. The selected argument is on each mass's own centered, anchored Hilbert space; average the bound after each calculation. No high stochastic eigenmode assertion for the full, unbounded Wilson Hamiltonian spectrum, physical OS transfer or retained static angular covariance follows. The frozen part is not the high scalar H₀ endpoint spectral tail of R138/R139: it appears *inside* propagation in the zero-momentum H₁ fiber. Even after elimination it can induce a nonzero low curvature at order k².

## 3. Selected-clock fourth response reduces to the difference of two traceless shear responses

This second result is a complementary reduction on the *original uneliminated* H,J,v of §1. The price of Result 1 does not imply the same derivative estimates for each separate vertex on an effective constrained dynamics. No such extra claim is needed.

Write ζ on Γ_(1/T), h=|ζ|, G_ζ=(H+ζ)^−1. For real d abbreviate v_j=∂_d^j v(0)/j!, J_j=∂_d^j J(0)/j!, and set
```
 w₀(ζ)=G_ζ v₀,       w₁(ζ;d)=G_ζ(v₁−J₁ w₀(ζ)),
 Y(ζ;d)=J₂ w₀(ζ)+J₁ w₁(ζ;d).                                         (5)
```
Use conjugate frequency in the left vectors, i.e. abbreviate `l_j = w_j(conjugate ζ)*`, `Y_L=Y(conjugate ζ;d)*`. Since H,J_j are selfadjoint, G_(conjugate ζ)*=G_ζ. Do not replace l_j by w_j(ζ)* at nonreal ζ. For the spatial polynomial w=w₀+ξw₁ and its corresponding holomorphic left row l=l₀+ξl₁ use the exact identity, B=H(ξ)+ζ and rows/columns v^L=v(conjugate ξ)*, v^R=v(ξ):
```
 v^L B^-1 v^R = l v^R+v^L w−l B w+(v^L−l B)B^-1(v^R−B w).
```
The left and right residuals start at order two, because both the constant and the linear equations defining w₀,w₁ and the dual rows are exact. Therefore the fourth coefficient is precisely
```
 (v₂*−Y_L)G_ζ(v₂−Y) − l₁ J₂ w₁
 + l₀ v₄+v₄* w₀ + l₁ v₃+v₃* w₁
 − l₀ J₄ w₀ − l₀ J₃ w₁ − l₁ J₃ w₀ .                               (6)
```
This calculation is valid on the unbounded operator domain since G_ζ maps into it and all perturbation vertices are bounded at finite cutoff. There are no hidden commuting-current or real-frequency assumptions; in particular the integrated quadratic term need not be positive at a complex frequency. The exact finite replay includes imaginary antisymmetric components. This is a second-variation residual in the same model, not a replacement by an assumed effective-mass dispersion.

**Actual payment.** At h≥1/T, use K_h=H+h and ||K_h^(1/2)G_ζ K_h^(1/2)||≤C, the exact v₀ inverse-energy bound, and the normalized version of (1) with q=h (δ/h bounded). With B₁=R√D+√A√M_m one has
```
 ||K_h^(1/2)w₀||≤C√M_m,                     ||w₀||≤C√(M_m/h),
 ||K_h^(1/2)w₁||≤C B₁/√h,                   ||w₁||≤C B₁/h,
 ||K_h^(-1/2)Y||≤C B₂/h,           B₂=A√M_m+√A B₁.                  (7)
```
In the last line ||J₂||≤CA and applying K_h^(-1/2)J₁K_h^(-1/2) to K_h^(1/2)w₁ uses its O(√(A/h)) bound. The reflected-frequency rows have identical estimates. The terms involving v₂ in (6), after removing Y_L G_ζ Y, have modulus ≤C[R⁴D/h + R²√D B₂ /h^(3/2)]. The other six discarded pairings have bounds, grouped by their vertices:
```
 v₄: C R⁴√(D M_m)/√h;              v₃: C R³√D B₁/h;
 J₄: C R⁴L² M_m/h;                  J₃: C R³L² B₁√M_m/h^(3/2).
```
All powers are integrable on the same contour with its 1/ζ factor: ∫ |e^(Tζ)| |dζ| h^(−j)/h ≤ C_j T^j for j≥0. Only j=3/2 can threaten the physical power. Using B₁,B₂ and A≤C R² L², the two j=3/2 prices together are bounded by
```
 C a² R⁴ L³ t^(3/2) (M_m+√(D M_m)+D).
```
The selected prefactor is O(β^(-47/32−3η)L⁴), so even the worst M_m term is O(β^(-17/32−3η)L⁴); any fixed additional logarithms in the D terms are harmless. Terms with T^1 or T^1/2 have an additional positive power of a, times at most poly(β) after applying the appropriate mass bound. For averages use Jensen on √M_m; no M_m² appears. In particular to this price all v₂,v₃,v₄,J₃,J₄ contributions in the *full* Taylor response have been removed, not just some dual rows at real ζ. What survives for each d is exactly
```
               Y(conjugate ζ;d)* G_ζ Y(ζ;d) − l₁ J₂ w₁ .               (8)
```
Both parts can still be as large as a power before the signed angular difference; don't infer that their absolute values vanish. R141's finite-grid κ and contact comparisons continue to apply. There is no claim that (8) is an OS covariance or that it is positive.

**Which original tensors does rotation actually compare?** In fixed axes put J_i=∂_i J, C_ij=(1/2)∂_i∂_j J, w_i=G_ζ(∂_i v−J_i w₀), all at k=0. Thus J₁(d)=Σ d_i J_i, J₂(d)=Σ d_i d_j C_ij. For real symmetric 4-by-4 strains E,F define
```
 Y_E(ζ)=Σ_ij E_ij [C_ij w₀(ζ) + J_i w_j(ζ)],
 L_ζ(E,F)=Y_E(conjugate ζ)* G_ζ Y_F(ζ)
           − Σ_ijkl E_ij F_kl w_i(conjugate ζ)* C_jk w_l(ζ).
```
The map is bilinear in real E,F, not asserted real or positive. Its diagonal on E=dd^T is exactly (8), including the minus contact. Use the proper-orbit averaging allowed in R141, not an unproved off-grid or SO(4) symmetry of the individual dressed tensors. For the axial orbit, strains are 4e_i e_i^T, averaged over i. For the diagonal orbit all 16 sign vectors ε occur equally by proper signed permutations (choose the parity of a coordinate permutation); strains are εε^T. The mean strain is I in both orbits. Let D_i=e_i e_i^T−I/4 and S_ij=(e_i e_j^T+e_j e_i^T)/2 for i<j. Subtracting common pure trace and both linear cross terms gives
```
 orbit_A L_ζ(dd^T,dd^T)−orbit_D L_ζ(dd^T,dd^T)
       =4 [Σ_i L_ζ(D_i,D_i)−Σ_(i<j) L_ζ(S_ij,S_ij)] .                (9)
```
In the sign orbit, dd^T−I=2Σ ε_iε_j S_ij, and E(ε_iε_jε_kε_l)=0 for two different unordered pairs. The two sets have exactly the same total squared Frobenius norm, Σ_i tr D_i²=3=Σ_(i<j)tr S_ij². Thus a rotation-invariant multiple of tr(EF) would match; *no such invariance is assumed*. Including R141's normalization, κ_t equals 16a² times the t-minus-s original inverse-Laplace integrals (each Γ_(1/T), weight e^(Tζ)dζ/(2πi ζ)) of the bracket in (9), up to o(1) at the longer selected or separately centered average clock. This specifies two physically normalized responses to compare: traceless diagonal strains versus off-diagonal shears, each containing the virtual quadratic response and the signed bare curvature contact. The equal trace is removed algebraically; equal shear responses on the actual model are **not** established.

**Scope and next step.** The frozen high resolvent is a genuine constrained linear solve in Q of the fundamental one-form operator. It cannot be discarded, replaced by the plaquette vacuum or transferred to an unproved boundary Hodge operator. The low localized stochastic spectrum and the signed difference in (9), together with the separate retained slow angular covariance, remain unpaid. No complete physical theory, D06 credit, new G or claim of an independent human referee. Exact checks and Lean below certify finite algebra/scale arithmetic, not the analytic compact Wilson estimates or continuum.

**Author replay.** From the project evidence workspace: `python3 -I -B r142_hodge/verify_hodge_static142.py`; native Lean 4.36/mathlib from its audit workspace: `PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/r142_hodge/HodgeStatic142.lean"`. The first strict Lean pass rejected a redundant ring tactic; final strict replay succeeded, eight finite declarations (noncommuting resolvent and Schur signs, contact, physical price and exponents) using only propext or the standard propext/Classical.choice/Quot.sound. The exact checker verifies genuine original inputs, full versus static Schur and completed fourth jets on complex noncommuting fixtures, a positive-pencil countercontrol against simply deleting high modes, all 256 tensor coefficients in (9), both trace weights and scale factors. These finite fixtures are not Wilson data.
