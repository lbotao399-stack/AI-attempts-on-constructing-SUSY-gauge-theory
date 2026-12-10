# R125 addendum: an actual constant-factor physical energy selector using O(log N) bare adjoint mass sheets (joint box)

D06 Issue #300 / PR #303, same original Wilson–Majorana source, compact R78 restoration, full true all-AP positive transfer and per-mass selection/averaging conventions as sector125.md (75126a179723d814f457bcee18e511b6274cae48). Native Dot Astra, operator Renko6626; no Codex. This addendum concerns the *prescribed* W→0 with W≫log N/N and W^(-1)≫R+b_*, in particular the actual joint calendar W~a~N^(-1/2). It does **not** apply on a fixed physical torus with NW bounded. Resolution is constant multiplicative factors on the energy gap, not a sharp discontinuous spectral endpoint, and the estimator can be numerically ill-conditioned.

## 1. Select the guard band before evaluating the gauge observable

Fix any constants 0<c₋<c<C<C₊ and a desired power D>0. Let d=floor(1/W), so dW→1; no divisibility assumption on d. Choose fixed 0<α<β₁<1 strictly bracketing the limiting heat interval as
```
 exp(-C₊) < α < exp(-C) < exp(-c) < β₁ < exp(-c₋).
```
The finite-calendar x=exp(-dh) values on the target h∈[cW,CW] then lie in [α,β₁] with a fixed positive margin. For h outside [c₋W,C₊W], x lies outside that interval with a fixed margin. Let m=ceil(A log(2N)), A a sufficiently large fixed constant depending on D and the guard widths; m denotes *filter order*, not the bare mass. Write J={ℓ integer : αm≤ℓ≤β₁m} and
```
 P(x)=Σ_{ℓ∈J} binom(m,ℓ)x^ℓ(1−x)^(m−ℓ),     P(x)^2=Σ_j a_j x^j .
```
For cofinal m, P(1)=P(0)=0 and 2 ceil(αm)≤j≤2m for every nonzero coefficient. The coefficient absolute sum of P is ≤Σ binom(m,ℓ)2^(m−ℓ)=3^m; convolution gives Σ|a_j|≤9^m=N^{O(1)}. On x∈[0,1], 0≤P(x)≤1 because it is a binomial probability. A fixed-margin binomial tail is ≤2 exp(−2mγ²) with any strictly smaller margin γ common to the two comparisons. For completeness, each centered Bernoulli log MGF has second derivative equal to the variance of its tilted Bernoulli, ≤1/4, so log E exp(t(S−mx))≤mt²/8; optimizing the two one-sided Markov estimates gives the displayed tails, including x=0,1 by continuity. Thus on the target P(x)^2≥1−N^(−D), and outside the expanded band P(x)^2≤N^(−D), by increasing A; exponents below can be chosen with spare room.

## 2. The literal observable, the finite thermal return, and its physical precision

Using the same genuine two-real transverse Fourier profiles and full thermal denominator as R120, let dw_p(h) denote their combined strict forward spectral weights. Let Q_t denote their separate centered compact scalar scores at t; below sum the two covariances, and set V_p(I)=∫_I dw_p for the same comparison (a directed complex forward weight is bounded by the previous fixed symmetrization factor). Form the actual staggered-in-time observable
```
 E_W = W^(-1) Σ_{j:a_j≠0} a_j Cov_{mu_r}(Q_0,Q_{jd}).
```
There are ≤2m+1 distinct offsets. Each full adjoint-only score is explicitly read on a wall of width O(R); no winding kernel or sector-normalized law enters. For cofinal N, all jd are at least 2 ceil(αm)d≫b_* and at most 2md=o(N). Spatial Fourier normalization is unchanged. The separated R101/120 signed comparison costs sp uniformly in these offsets. The polynomial amplification W^(-1)Σ|a_j| still costs sp relative to the original normalized source. The tie is multiplied by Σa_j=P(1)^2=0, so no spurious DC projection or contact from times 0,N. The two true arcs, evaluated on the same strict weight, give exactly
```
 E_W = (1/W) ∫ [P(q^d)^2 + q^N P(q^(−d))^2] dw_p(h) + sp, q=e^(−h).
```
The second term is nonnegative but cannot be thrown out by applying a binomial probability bound at q^(−d)>1, nor by replacing the true transfer with a compact-law covariance matrix at every time.

**Uniform return control.** Put y=e^(dh) and choose a fixed t₀>0 sufficiently small that t=e^(t₀)−1<1 and 2 e^(t₀) t^(1−β₁)<1. For 0<h≤t₀ W, dW≤1 gives 1≤y≤e^(t₀), and since m−ℓ≥(1−β₁)m, the unsigned defining sum bounds |P(y)| by [2e^(t₀)t^(1−β₁)]^m. Above t₀W, use |P(y)|≤3^m y^m, hence q^N P(q^(−d))^2≤9^m exp(−(N−2md)t₀W). Because NW/log N→∞ and md/N→0, this last expression is below N^(−D) eventually for each fixed A,D. The small-h return is also ≤N^(−D) by increasing A. This covers the exact thermal return down to arbitrarily small positive gaps; no lower spectral gap or positivity of a signed Gibbs density was assumed.

The strict DC multiplier (1−q^N)(1+q)/(1−q)≥1+q≥1 for N≥1, hence the R120 genuine DC bound gives ∫dw_p≤B_m (B_m here is the original per-bare-mass budget, not the filter order); at the common selection/in permitted per-mass average it is O(beta^(1/3)). In particular the following sandwich holds:
```
 (1−N^(−D)) V_p([cW,CW])/W − sp ≤ E_W
 ≤ V_p([c₋W,C₊W])/W + O(B_m N^(−D)/W) + sp.
```
At any fixed D>3 the additive spectral leakage is o(W²) since W≥2π/N and the per-mass budget is polylog at selection/in average. Arbitrary fixed higher polynomial precision is available by increasing A. The corresponding selected single E_W is O(B_m), using the true physical axial drop bound for V_p([c₋W,C₊W])/W (R120 eqs. (1)–(3)). Thus, up to the guard regions and o(W²), this is a band-*isolating* measurement, not just positivity/one-sided domination by higher or ultraslow gap contributions; no physical smallness of the surviving mass is proved. The existence of a stable numerical inversion under finite measurement error is not asserted: the cost of reconstructing E_W from perturbed individual correlators is the explicit polynomial condition bound above. R103 conditional_bandpass_candidate.md had a fixed-order positive energy window with potential outside contamination; the growing order here is justified by logarithmically many actual separated local sheets, the compact sp budget and enough physical clock length for the exact return. Neither this nor the fixed-volume staggered supplier controls the whole angular H3, the hard window, a tuned mass, or D10. No route, credit, G or score change.

**Scope of formal checks.** SpectralFilter125.lean verifies the two-arc polynomial sewing over arbitrary finite real coefficients, tie removal, positivity and two-sided scalar cut estimates. verify_spectral_filter125.py does rational finite thermal traces, signed coefficient and suppression controls including the genuine return outside the unit interval. The binomial concentration, original measure comparison and asymptotic scale estimates are analytical, not an end-to-end Lean formalization.
