# R159: a volume-free normalized score and admissible nearby affine laws for the literal E14 shear

D06 Issue #300 / evidence PR #303; Renko6626; original Wilson–Majorana, native Dot mathematical derivation, no Codex. Scientific input b97d40db652a8e0e1ecdb2262f6753c200f3a1cb, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Actual compatible equal even all-AP torus, homogeneous real strict inner-subpole mass, β=4 log N and R134 positive compact finite-read μ_c. Inputs: R134 clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 §§1–3; actual E14 Equation (4) and Wilson specialization §9 of covariant_translation_stress_dec09.md c0622959cf28b586e86b71bf18abdea4ca146998; R150 marked_angular_flux150.md 8c78149b5bbf8e5ce6f5f93d73200871c4cb854d §§1–2; R154 mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c; R158 transported_heat_ward158.md 3999db9b06897ba1766b2f9f4e16ce38a6bc39f0 §3. Fix product geodesic link scale as in R158.

**Result.** For the complete first affine E14 log score d=div_μ Y with a deterministic ε profile, the true calibrated positive law satisfies log E exp(τ d)≤Cβτ²||ε||₂² on the whole real line. This includes the link/Haar term and the finite trace (not their separate fluctuations). For unit ℓ² profile, the actual affine paths used to generate the complete source jet preserve finite interaction range, the strong-fiber conditional gap and conditional variance comparison, and retain a polynomially cheap score truncation. This opens a genuine literal-E14 source version of differentiated heat replacement for normalized profiles. The physical R152 compensated global shear has ||ε||₂ of order N³, so this normalized result alone does not pay its physical deformation.

## 1. Weighted-divergence concentration on the actual law

Use the literal real E14 gauge field Y and fermion operator B_F={ε,∇_ν^c}/2, and set L=YD+[D,B_F]. The gauge affine coefficient is G=YS_g−div_Haar Y. Write H_0=γ5D, K=γ5L, and T(H)=Tr L_R(H)/4, with L_R the actual clipped R134 polynomial. The actual affine log density before scalar normalization is
    ℓ_s=−S_g−sG+T(H_0+s K).
By finite trace-similarity invariance at s=0, its derivative is
    d=−G+T'(H_0)[K]=div_Haar Y+Y(−S_g+T(H_0))=div_μ Y.
In particular E_μ d=0. This is the exact combined score; splitting its large terms loses weighted-divergence structure. No replacement by a tilted signed or ungated divided Pfaffian is made.

Let e denote a stored link, W_e=sum_{x dist(x,e)≤c}|ε_x| for a fixed c larger than the literal clover read, using periodic lower-left bases. It has ||W||₂≤C||ε||₂. With the smooth compact SU(2) left frames, the literal E14 endpoint formula gives
    |Y_e|≤ C W_e ,     |∇_{e'}Y_e|≤C W_e 1_{dist(e,e')≤c}.
The estimate includes the endpoint adjoint and frame coefficients. A fixed number of link derivatives of those local words obeys the same deterministic bound (enlarge c once). Consequently ||Y||₂²≤C||ε||₂², and the covariant acceleration obeys
    Σ_e |(∇_Y Y)_e| ≤ C Σ_{e,e':dist≤c} W_e W_e' ≤ C||ε||₂².
The same bounded-incidence sum bounds |Y div_Haar Y|: Haar divergence in each left invariant frame is the derivative of its own coefficient, then one more neighboring derivative against Y. Compact smooth bounded coefficients and their derivatives do not depend on N; no derivative of ε, which is prescribed as lattice data.

Set ℓ=−S_g+T(H_0). The actual Wilson action and R134 §§1–2 imply sup_e ||∇_e ℓ||≤Cβ and ||Hess ℓ||op≤Cβ for every compact field. Thus
    |Yd|=|Y div_HaarY+ Hessℓ(Y,Y)+〈∇ℓ, ∇_Y Y〉|
        ≤ Cβ||ε||₂².                                                   (1)
For P(τ)=E exp(τ d) on this finite compact law, exact Haar integration by parts gives P'(τ)=−τ E[(Yd) exp(τ d)]. Hence |(log P)'(τ)|≤C β |τ| ||ε||₂², proving the asserted bound on both real half-lines and Var(d)≤Cβ||ε||₂². In particular for ||ε||₂≤1 one can take U_D=C_D β to beat every prescribed N^(-D) in E|d|^j 1_{|d|>U_D} at fixed j. This uses β=4 log N and full positive law, not the strong set or mass derivative MGF.

## 2. Nearby real E14 affine laws, not merely the first-order flow

Assume ||ε||₂≤1; the homogeneous mass stays in the original admitted window. The literal AP Wilson D and the clover/fermion stencil give H_s fixed matrix-hop range, exact compatibility, spectral margin on the R134 interval for |s|≤β^(-B) with B sufficiently large fixed, and ||K||HS≤C. In a geodesic link direction v set Geod_U(v) with component norms fixed, and use derivatives Ḣ and Ḧ in that path. The fixed bounded SU(2) words, fixed spin-color block dimension, and bounded incidence give
    ||Ḣ_s||HS + ||Ḱ||HS ≤ C||v||₂,
    ||Ḧ_s||₁ + ||K̈||₁ ≤ C||v||₂².                                   (2)
For the latter expand each second local derivative into its finite rank supported block, sum the trace norms and apply 2|v_e v_e'|≤|v_e|²+|v_e'|² over fixed incidence. Each affine derivative of the gauge coefficient G has the same local read; its one-link derivative and Hessian operator are ≤Cβ (up to the harmless ||ε||∞≤1), directly from its literal plaquette/Haar words. These are geodesic second derivatives on the product, not derivatives of gate indicators. The apparent extensive number of trace sites is absent in (2).

For each fixed n≥2, the spectral divided-difference expansion of the n-th Fréchet derivative of T obeys
    |T^(n)(H_s)[J_1,...,J_n]| ≤ C_n poly_n(β) Π_j ||J_j||HS.             (3)
Indeed take n−1 divided differences of L_R', bounded by its (n−1)-st derivative, uniformly including repeated nodes. Markov inequalities for the actual bounded polynomial of degree polyβ give a fixed power of β for each n. The entrywise-absolute cyclic sum after the trace is bounded by the product of HS norms: use Schatten two/two for two matrices and operator≤HS for the rest, on the matrices of entrywise absolute values. This does not assume an entrywise Schur multiplier bound. In first derivative, use |T'(H_s)[J]|≤polyβ||J||₁. The spectral interval is fixed; at base use R134's sharper joint Hessian, not the crude (3) as if it were ≤o(β).

Taylor and (3) give ℓ_s−ℓ_0=s d+O(s² polyβ) uniformly. Normalizing and using (1) supplies
    log(dμ_s/dμ_0)=s d+O(s² polyβ),      E_0[(dμ_s/dμ_0)²]≤C              (4)
by Jensen for the denominator and the real MGF upper bound. The first true centered log score at a nearby real s differs from d by O(|s| polyβ) pointwise, since ||K||HS≤C controls its derivative; R134 Chebyshev polynomial derivatives do not add a volume there. Each higher fixed log jet is uniformly bounded by polyβ before normalization, and normalization/center derivatives involve only fixed moments of d. With Hölder in (4) and (1), all the fixed moments and tail orders needed for actual normalized jets are uniform on |s|≤β^(-B). Even on weak fields the reader sup and arbitrary fixed jet operations are only polynomial in N (rank and the finite polynomial interval estimates suffice).

## 3. The true perturbed conditional fibers still meet the relative heat proof

The positive δℓ_s=ℓ_s−ℓ_0 can be differentiated once in s at fixed links, also after taking one or two geodesic derivatives. For the second use
    ∂_s d_v² T(H_s) =
       T'''(H_s)[K,Ḣ_s,Ḣ_s]+2 T''(H_s)[Ḱ,Ḣ_s]
       + T''(H_s)[K,Ḧ_s]+T'(H_s)[K̈].
Equations (2),(3), with the first-order trace norm for the last term, give
    ||Hess δℓ_s||op ≤ |s| polyβ .
A fixed unit single-link derivative in the analogous first-geodesic formula is ≤|s| polyβ: T'' uses two HS norms and the other term T'(H_s)[Ḱ] uses the trace norm of a bounded fixed-rank stencil. Hence the perturbed one-link logarithmic oscillation relative to its base conditional, holding every other link fixed, is O(|s|polyβ). Choose B large enough that both estimates are ≤1. The bare Wilson plaquette-star strong set for every R154 dense mask is kept unchanged. On each strong fiber, its one-link gaps therefore remain ≥cβ by one-dimensional-density comparison, and the off-diagonal conditional Hessian still has norm O((1+logβ)²) since the plaquette-separated base gauge part is a sum of one-link terms. The integrated Bochner proof of R154 and the fractional-retention proof of R157 apply with the actual perturbed density. By (4) the weak-fiber probability is at most C (N^(-547/32)+sp)^(1/2), for each mask with its own event, not a union over translated masks. Same exact polynomial closed-word range O(R) after this affine tilt, so the finite propagation of guarded heat-bath updates also persists. The density and conditional gap are not inferred from Lie flow at finite s.

For affine ordinary mass reader directions of norm one, the all-field sup is ≤polyβ N² (at s=0 the R134 rooted bound gives O(N²)). Its change at nearby s has sup norm O(|s|polyβ) by (3), since the site insertion and K both have bounded HS norms. For the base second moment uniformly over directions, take t_0=c/β and apply R134(6) to ±t_0 g: cosh t_0 X≥1+t_0²X²/2 and log MGF ≤B_m t_0²+sp give E X²≤C M_m at the selected mass. The argument also splits real/imaginary profiles. Split into |d|≤U_D and its complement before applying (4); the latter contribution is sp to any fixed needed power by (1) and the polynomial reader sup. Thus the covariance operator applied to the entire ℓ² site-profile space has operator norm O(M_m+1) on all these actual real nearby laws. A mere diagonal Fourier bound would not be enough after breaking translation symmetry. This proves the source-family hypotheses needed to extend R157's actual local/dense heat replacement without silently freezing the law.

**Scope.** For any normalized sine or chart we have an actual exponential score bound and real Wilson perturbation interval. Multiplying all results by N³ for the literal R152 whole-torus sine is not paid by the above estimates. No signed angular contrast, full tuned hierarchy, or D06 closure. Finite tests only certify bounded incidence, elementary exponent arithmetic and the compact divergence sign; independent analytic review checks the use of actual Wilson and full R134 trace.
