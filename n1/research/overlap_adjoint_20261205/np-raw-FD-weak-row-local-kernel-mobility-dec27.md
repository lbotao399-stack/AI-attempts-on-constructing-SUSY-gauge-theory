# Weak raw FD cutoff bound and local overlap zero-mode energy: actual positive saturation moment target

27 December 2026 UTC. Signed 947_breaking_scope. Research only, no grade/repo changes. This sharpens np-raw-FD-zero-mode-cutoff-bound-dec27.md and the exact raw defect/saturation identities in np-raw-FD-descendant-EOM-match-dec27.md. Use all-axis AP spin, gauge periodic, actual Safe collar and literal half-overlap. The result substantially weakens the sufficient kernel regularity condition; no physical continuum f is proved.

## 1. Weak row bound requires only first covariant differences

Keep P_μ^±=T_μ^{±1}−I, ∇^±=P^±/a, B=½Σ P^+P^−, K=aγ∇_c, W=B+K, H²−1=W*W−2B, gap h0²≤H²≤M. On exact zero v, K v=−Bv−(W−1)f_*(H²)(W*W−2B)v, f_*(t)=(t^-1/2−1)/(t−1). Put a covariant test row Y, the appropriate chiral curvature/color/profile contraction, in Hermitian-pair notation (any complex bilinear row rewrites via conjugated coefficients; spin/charge phases are fixed). Move (W−1)f_* to Y: Z=f_*(H²)(W*−1)Y. Exact covariant difference summation by parts gives
 |〈Y,Kv/a〉|≤Ca A₁(v)(A₁(Y)+A₁(Z)).
Indeed B form uses one first difference of each vector; W*W term is 〈W Z,W v〉, and W is a finite linear combination of first differences.

Covariant shift commutators [T_ν,T_μ^±] are shifted plaquette defects with bounded unitary transport. Consequently [T_ν,H], [T_ν,H²] and [T_ν,W*] have finite propagation and operator norm≤Cδ, where δ=max represented plaquette defect on the actual collar. Uniform gap analytic functional calculus gives ||[∇,f_*(H²)]||≤Cδ/a (contour resolvent or convergent series and product commutator). Covariant ∇Z by exact commutator then satisfies
 A₁(Z)≤C[A₁(Y)+δ a^-1 ||Y||₂].
For Y=fF, product difference gives A₁(Y)≤C_f(F₁+F₀) with smooth f derivatives. E_av in prior note uses Av−1=(P^++P^-)/2, hence ||(Av−1)v||≤Ca A₁(v), similarly F; no second differences needed in weak pairing. Therefore exact physical smeared residual row bound on every admitted U is
 ** |E_cut(f)|_K| ≤ C_f A₁(K)[a(F₁+F₀)+δ F₀]. **
All normalizations remain the same as prior note: physical weighted kernel frame, source scalar separately exact.

A stronger local L⁴ version replaces δ F₀ by a²||P||₄||F||₄, P(x) local sum of neighboring represented plaquette defects divided by a². Proof: [T,H²]g and [T,W*]g finite stencil, each coefficient bounded by local defect; Hölder gives norm₂≤C||δ(. )||₄||g||₄. Write f_*(H²) in a convergent analytic power series in K*=1−H²/c*, with c* chosen larger than spectral maximum and norm K*≤r<1; coefficients at worst polynomial/subexponential, absorbed in a slightly larger r. The nth power has propagation Cn and ℓ² norm≤r^n, implying ℓ^p operator bound C(1+n)^4 r^n for 1≤p≤∞ by row/column Schur (number of sites in radius Cn is ≤C(1+n)^4, even on torus). Commute T through each factor by exact telescoping:
 ||[T,K*^n]Y||₂≤C||δ(.)||₄||Y||₄ Σ_{j<n}(1+n)^C r^{n−1}.
Summing yields ||[∇,f_*]Y||₂≤Ca ||P||₄||Y||₄. The same for W* and bounded ℓ⁴ norms of these operators. Thus
 ** |E_cut(f)|_K| ≤ C_f A₁(K)[a(F₁+F₀)+a²||P||₄||F||₄]. **
This is a direct first-derivative estimate without assuming smooth geometry, gauge choice, or H²-regularity of the zero mode.

With the separate cubic smeared probe g, previous discrete Kato H¹→L³ bound gives the oriented determinant upper
 C_{f,g}[a(F₁+F₀)+ min(δF₀,a²||P||₄||F||₄)] A₁(K)(1+A₁(K))³.
It has only first kernel derivative powers; no A₂. It holds for pure saturated ν=−4 minimal K. The integer wrong-chirality row is excluded by exact index selection; actual normalized mixed labels must be decomposed as before.

## 2. Local energy bound for exact overlap zero modes

Define C_μ=(T_μ+T_μ*)/2, S_μ=(T_μ−T_μ*)/(2i), b_μ=1−C_μ=P_μ*P_μ/2 with P_μ=T_μ−I. Then b_μ²+S_μ²=2b_μ exactly. Since K=iΣγS, H²=(B−1)²−K²+[B,K]; separate ordinary positive single-direction pieces:
 H²=I+Σ_{μ<ν}{b_μ,b_ν}+ finite commutators of S_μ,S_ν and b_μ,S_ν (fixed spin matrices).
For μ≠ν,
 b_μ b_ν+b_ν b_μ
 =P_μ* b_ν P_μ + ½[P_μ* [P_μ,b_ν] + [b_ν,P_μ*]P_μ].
The first term positive. Each remaining commutator is finite propagation, a bounded sum of parallel shifts with local plaquette deviation. In its quadratic form, 2|x||y|≤|x|²+|y|² bounds it by C Σ δ_loc(x)|v_x|², where δ_loc is sum of defect norms within a fixed stencil neighborhood (including signs, all transported unitary). Thus deterministic form
 A=H² ≥ I−C V, V=diag(δ_loc)≥0.
This alone need not make I−CV positive at the full Safe collar; do not assume extra smallness.

Repair using positive resolvents. A≥h0²I and A+CV≥I, hence monotonicity sqrt(A+CV)≥I. For s>0, R_s=(A+s)^−1, the difference R_s−(A+CV+s)^−1 satisfies
 0≤R_s−(A+CV+s)^−1 ≤ C R_s V R_s
by factoring R_s^1/2 and t/(1+t)≤t for positive matrix t. Resolvent integral for sqrt then gives in quadratic forms
 I−|H| ≤ sqrt(A+CV)−sqrt A ≤ (C/π)∫₀∞ s^½ R_s V R_s ds.
The finite propagation of A and uniform gap/bound give pointwise block kernel bound C(h0²+s)^−1 e^−c dist(x,y): use Neumann series with denominator M+s and norm ratio ≤1−(h0²+s)/(M+s)≤1−h0²/M, starting at order proportional to distance. Matrix block dimensions finite. Cauchy/Jensen with summable exponential row kernels yields
 〈v,R_s V R_s v〉 ≤ C(h0²+s)^−2 Σ_x (w*δ_loc)(x)|v_x|²,
w a fixed positive exponential convolution in lattice distance (periodic finite geometry, uniform sum). The s-integral is finite. Thus for chiral exact zero mode, using signH v=−Γv and the exact expectation 〈B〉=1−〈|H|〉,
 ** A₁(v)² ≤ C a⁻² 〈v,Ṽv〉, Ṽ=diag(w*δ_loc). **
This local-weighted estimate holds on *all* admitted fields, not merely smooth refinements or an extra-small collar. A₁ counts both shift directions; constant absorbs duplicates. In physical units P̃=a⁻² w*δ_loc is a local exponentially smeared plaquette magnitude.

For p>2 and normalized v, Hölder and discrete Kato/Gagliardo–Nirenberg give A₁²≤C ||P̃||_p ||v||_{2p/(p−1)}² ≤ C ||P̃||_p(1+A₁^{4/p}). Thus A₁≤C(1+||P̃||_p^{p/(2p−4)}). At p=2 the bound is critical and no global absorption follows unless curvature L² is sufficiently small; topological sector has a nonzero action barrier. This illustrates why integrated action alone does not give uniform physical zero-mode regularity.

## 3. Reduce needed kernel moments to actual positive C14 source coefficients

In minimal charge−4 sector K has complex dimension4 and quaternionic dimension2. Let p_x=Tr_H(P_K E_x|_K)≥0, Σ_x p_x=2, using counted site projections E_x (equivalently physical probability weights in weighted frame). Then max_{||v||₂=1,v∈K}〈v,P̃v〉≤Tr_C(P_K P̃|_K)=2Σ p_x P̃_x. For k≥2 Jensen with probability p_x/2 proves, including constants,

 A₁(K)^k ≤ C_k Σ_x p_x P̃_x^{k/2}.

This is not simply a symbolic functional of kernel eigenvectors. It equals a precise nonnegative saturated **mass-pair source moment**. Under positive minimal-kernel mass saturation law μ_sat (density w e^-βW [m²]Pf / its integral), exact mixed Moore determinant coefficient of one centered mass mark with gauge-dependent scalar profile P̃_x^{k/2} and another uniform positive mass mark has ratio Tr_H(P_K M_{P̃^{k/2}}|_K)=Σ p_x P̃_x^{k/2} to [m²]Pf. The uniform second profile is identity on K, so trace (not twice trace) follows dim_H K=2. Scalar weight is gauge invariant nonnegative, possibly non-polynomial but bounded at fixed N by collar; exact full finite saturated source integrability includes it, or approximate uniformly by continuous gauge-dependent weights. Sectors with extra kernel vanish at degree four, and the source-free denominator Z0 is treated only after gauge integral. This uses no inverse at zero and no signed cubic positivity. Products with positive global curvature norms can be retained as gauge-dependent scalar weights in the same mass pair.

Since A₁(1+A₁)^3≤C(1+A₁⁴), determinant expectation is therefore controlled by **the same positive weighted mass-pair coefficient** with multiplier 1+P̃² and the gauge-dependent scalar
 M_a(U)=a(F₁+F₀)+min(δF₀,a²||P||₄||F||₄).
More exactly using the source scalar S_BT,N and T_- mass fugacity, sufficient condition for the bare mismatch is
 |S_BT,N| T_- E_sat[M_a Σ_x p_x(1+P̃_x²)]→0
in selected cutoff then volume order, along with actual higher-label matching and nondegenerate Gram. This replaces the prior higher zero-mode derivative condition by a directly computable positive mass-source moment. The signed target itself is not equal to this bound.

## 4. What C14 actually supplies and what remains

Refetched exact measure_and_chiral.md **1fd51842e3580d4434ec28a75565c891257b1d13**, §4: all ordered finite source coefficients are Pfaffian minors; a full minimal kernel saturating insertion is the nonsingular complement Pfaffian times determinant; gauge-dependent rows allowed under specified integrability. Its positivity and undivided finite polynomial statements are exact but contain no uniform physical bound on the above P̃²-weighted mass pair. Quantitative_normalization.md **1c0b440b9dcc571ae4941fc828af3ff8a3554c9d**, §4, gives positive lower bound from link neighborhoods with factors exponential in lattice volume; not a uniform probability/mobility bound for the saturated sector. Existing strictly positive mass-pair diagnostic and moving low bilinear calibration from np-charged-saturation-continuum-target-dec27.md establish some source convergence/nonnegativity, not physical weighted curvature moments or strict lower limits. Uniform marginal zero-mode density (translation invariance) also does not control its correlation with local large plaquette fluctuations.

For smooth fixed connections P,F_j bounded and M_a=O(a), kernel moments bounded, consistent with previous strong regularity. For rough interacting raw fields a physical plaquette magnitude P=δ/a² and covariant F₁ are UV-singular; no reason their positive unrenormalized moments should be bounded as a→0. Even signed renormalized curvature correlator bounds do not imply positive moments of P̃² at the mass zero-mode location. The exact source hierarchy can in principle represent these weighted marks but its usual finite renormalized subtractions are not upper bounds for their positive unrenormalized expectation. A block-smoothed replacement would require actual raw-to-blocked source/EOM comparison; no silent use of smooth-field geometry is justified.

Conclusion: universal weak determinant estimates and an explicit single positive mass-source criterion now isolate what an ensemble result would need. The exact higher source f remains unidentified in independently fixed raw scheme. No physical lower bound, no NP value or grade change.
