# Actual scalar spectral middle requirement as a midpoint-subtracted physical time moment

D06 Issue #300 / PR #303 input 89d752867b3aef52c7bf479b0bbe758cfa1165dc, human Renko6626, native Astra astra_measure, independent counterexample. Same original Wilson–Majorana signed strict-subpole regime as scalar_spectral_tail.md, fixed physical torus P=Na, β=4logN/K, admitted even N≥12 sufficiently large, no Ward tune. This is a two-sided real-space reader for the positive physical second divided difference and a genuinely bounded initial time window at common selected masses. It does not estimate the remaining long-time reader or the undifferentiated physical scalar spectrum.

## Actual centered slice amplitude and pair price

Use signed_scalar_spectral_bracket.md §3 at this pin and owner n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md@026868f6d646f1f81d6fb867048f63acaa0fe013 Eq3,4. Original all-AP positive physical transfer X with Z=Tr X^N original signed normalization, no change of Gauss projection or seam. Quantize along one chosen coordinate. Write V_s=N³. Fix transverse lattice frequency k_perp and real profiles f_c(y)=cos(2π k_perp·y/N), f_s analogous. The actual one-slice logmass derivative with coordinate f/(1+m), hence first additive mass derivative f, gives bounded Hermitian canonical insertion A_f in the normalized kinetic polar, centered Abar_f=A_f−Tr(X^N A_f)/Z. Equal-slice excess nonnegative. At t in 1,...,N−1 define

G(t)=1/(Z V_s) Σ_(f=c,s) Tr[X^(N−t) Abar_f X^t Abar_f]. (1)

This is exactly the partial transverse Fourier of the complete connected signed scalar H(t,h) (the logmass contact only at coincident site), because cos phase products plus sine products equal the cos of displacement and translation gives V_s. The t=0 extension of (1) differs from H by positive equal-slice excess b only. In a positive transfer eigenbasis on support, for each unordered pair λ_i>λ_j>0 put r=λ_j/λ_i∈(0,1), s=(1−r)^2/r and W_ij=λ_i^N/(Z V_s) Σ_f |Abar_(f,ij)|². Then
G(t)=C0+Σ_(i,j) W_ij(r^t+r^(N−t)), C0≥0, W_ij≥0. (2)

C0 collects all equal-transfer-eigenvalue entries after actual thermal centering. It need not vanish. Both arcs present, no absolute energy restriction. Centered Hermitian operator and positive trace ensure G≥0, symmetric t↔N−t and nonincreasing for 1≤t≤N/2 (pair difference (1−r)[r^t−r^(N−t−1)]≥0 up to midpoint). Absolute convergence follows from actual bounded A_f and finite trace (or increasing positive finite spectral truncations). Missing zero support modes excluded by original polar construction.

As in scalar_spectral_tail.md, static μ atom for each pair is W_ij(1−r^N)(1+r)/(1−r). For three fixed distinct positive integer normal Fourier samples, Z_i,a=4 sin²(π k_i/N)/a² converge to distinct positive physical values, hence in a compact positive interval uniformly. Denote D_a the second divided difference of actual physical a^-2 Hhat_A at those Z_i,a, excluding ω=0. Its nonnegative pair coefficient is
D_a=Σ W_ij a² (1−r^N)(1+r)(1−r)/[r Π_i(s+a²Z_i,a)]. (3)

As before b affine contact disappears, d zero-frequency atom excluded; (3) is exact original scalar pressure response, not static approximation of a transfer sector.

## Uniform real-clock reading, all gap ratios

Let d(t)=min(t,N−t) for cyclic t, w_t=d(t)^6 if d(t)≥3 and zero otherwise, Δ²F(t)=F(t+1)+F(t−1)−2F(t). By (2), Δ²G(t)=Σ W s(r^t+r^(N−t))≥0 wherever w_t nonzero. Define actual complete half-amplitude arrays U_f(t)_(ij)=(Z V_s)^−1/2 λ_i^((N−t)/2) Abar_(f,ij) λ_j^(t/2), both ordered eigenpair labels. Then Σ_f||U_f(t)||²=G(t), and ⟨U_f(t+1),U_f(t−1)⟩=||U_f(t)||² since relative eigenvalue factors reciprocal. Consequently

Δ²G(t)=Σ_f||U_f(t+1)−U_f(t−1)||² (4)

exact, t=3,...,N−3 ensures original disjoint scalar slots, even at t±1. Literal fine shift of thermal clock arrays, not differentiated projection/contact replacement.

Put S_N(r)=Σ_(t=3)^(N−3) d(t)^6(r^t+r^(N−t)). For 1/2≤r<1, ξ=−log r∈(0,log2]. S_N(r) ≍ min(N^7,ξ^-7) uniformly N≥12: upper bound C N^7, also 2Σ_(t≥1)t^6 e^-ξt≤C ξ^-7 from comparison with ∫_0^∞(x+1)^6e^-ξx dx. Lower take M=floor min(N/2,ξ^-1); if M≥6 then t∈[ceil M/2,M] are legal, ≥3 and exp≥e^-1, giving ≥c M^7. If M<6, N/2≥6, hence min(N,ξ^-1) bounded by 6 and legal t=3 term ≥3^6/8 supplies uniform constant. For 0<r≤1/2, t=3 lower and d≤t upper by 2 r³ Σ_(j≥0)(j+3)^6 2^-j give S_N(r) ≍r³ uniformly. Equality r=1 kept in C0, annihilated by Δ².

For 1/2≤r<1, 1−r≈ξ, 1−r^N≈min(1,Nξ), s≈ξ². Fixed P and compact positive Z_i imply Π(s+a²Z_i)≈(ξ²+N^-2)^3. Divide weight in (3) by a² W; comparable to
ξ min(1,Nξ)/(ξ²+N^-2)^3 ≍ ξ² min(N^7,ξ^-7) ≍ s S_N(r).
For r≤1/2, numerator (1−r^N)(1+r)(1−r)/r ≍r^-1, s≈r^-1, denominator ≍s³ (fixed P, large N), so same quotient ≍r²≍s S_N(r). Constants depend only P and compact positive samples, not r,N,m. Sum positive W by Tonelli; (2)–(4) prove
D_a ≍ a² Σ_t w_t Δ²G(t). (5)

No selected mass required for (5), merely native actual source regime. Central physical gaps ξ≈a require total bare normalized spatial slice Gram pair weight O(a³) for bounded physical D: W contributes O(a^-3 W) there, two thermal arc factors order one at t≈N. Actual engineering source normalization a^3-spatial smearing of mass a^-3 times lattice mark gives Σ_y f M_y, i.e. √V_s times normalized source in (1).

## Exact midpoint subtraction and quantitative time window

Periodic weight second difference c_t=Δ²w_t zero at d=0,1, equals729 at d=2, 2638 at d=3, 30d^4+30d²+2 at d≥4 except midpoint. At t=N/2, c_t=2(N/2−1)^6−2(N/2)^6<0. Sum c_t=0 by periodic telescoping. Exact periodic summation by parts:
Σ_t w_t Δ²G(t)=Σ_(t≠N/2)c_t [G(t)−G(N/2)]. (6)

Every right term nonnegative by monotonicity; t=0,1 coefficient zero, b contact absent. Symmetry and c_t≈d(t)^4 away midpoint give positive physical moment criterion
D_a ≍ L_a := a² Σ_(t=2)^(N/2−1)t^4 [G(t)−G(N/2)]
              = a^-3 Σ_(t=2)^(N/2−1) a (at)^4 [G(t)−G(N/2)]. (7)

Positive source-specific fourth time moment after midpoint subtraction, removing entire equal-energy constant. Necessary and sufficient for boundedness/vanishing of physical second divided difference at chosen triplet, not full angular cancellation.

On common selected masses of mass_selected_variance.md (2), with L_N=β^15/16, exact static Hhat_A(0,k_perp)≤Hhat_A(0,0)≤C L_N and all G≥0 plus b≥0 imply Σ_t G(t)≤C L_N. Same normalized mass-average bound. For 2≤T<N/2, initial portion (7) ≤C a² T⁴ L_N. Fixed η>0, T=floor[a^-1/2 β^(-15/64−η)], eventually 2≤T<N/2 and T≫polylog β. Initial portion O(β^-4η)→0, at all selected masses and interval average. Remaining time reader just long fine-unit lags t>T. No bound on long portion from static sum; crude a^-2 L_N, two powers short.

## Actual gauge-only long reader on original signed thermal law

At t≥2, partial spatial Fourier of H2 in frozen_loop_rotation.md gives G(t) as covariance of q in whole tagged allAP positive lift plus actual direct ℓ=−½tr G_yz G_zy and rare per-pair error. B2 all-field site-block estimate implies partial transverse sum of absolute ℓ(t,h) ≤Cβ³ exp[−c d(t)/β] by periodic spatial shell summation. Its contribution to (7) bounded by C a²β³ Σ t^4 exp(−ct/β)=O(a²β⁸) plus midpoint term C a²N^5 β³ exp(−cN/β), superpolynomial. On long t>T even first term superpolynomial since T/β grows a power of a^-1 up to logs. Original signed rare and physical/allAP seam errors pay finite spatial sums and fourth weight (polynomial V,N) superpolynomially. tag_free_scalar_loop_source.md §1 reads qpoly=q^n using finite closed original hopping words n=ceil β³; all-field bounded polyβ and uniform rare-good comparison give superpolynomial covariance replacement. These closed words have no winding and unchanged by AP seam changes. Let C_poly(t,k_perp) denote partial spatial Fourier covariance of this actual gauge-only coefficient under original signed physical AP law. Then long portion of L_a equals

a² Σ_(t=T+1)^(N/2−1) t^4 [C_poly(t,k_perp)−C_poly(N/2,k_perp)] + O(a^p) (8)

for every fixed p. The sum in (8) need not termwise nonnegative, but differs from positive original complete scalar reader by superpolynomial error; no new independent gauge law. On selected common m, or normalized mass average, (5)–(8) show bounded/vanishing physical axial second divided difference iff this long midpoint-subtracted actual gauge source moment is bounded/vanishing, with initial time window proved negligible. Real-space weighted supplier using actual source measurable without spectral eigenbasis; not estimate of remaining covariance. Owner PR268 55d64e2902e41205ecc418fcd42e0fe34c8f continuum/X3_INTEGRATED_CURRENT_HEAT_COMPACTNESS_SHEAR_BRIDGE.md gives odd-current heat compactness on differentiated slots, not this even undifferentiated long mass reader; NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION.md controls one-slice spectral pressure, not fourth clock moment; RG_NATIVE_JOINT_HEAT_ACTION_AND_SCALAR_SOURCE.md conditional heat response does not estimate integrated ancestral dependence. No tuned trajectory, volume limit, diagonal RP or D06 closure.

Evidence: actual strict Lean4.36 six finite scalar identities, endpoint propext only other standard3, no warnings/sorryAx. Python exact 80+2760+1420+2400=6660 controls including midpoint weights, two-arc clock, time cutoff and rational DD. Analytic comparability proof independent of finite checks.
