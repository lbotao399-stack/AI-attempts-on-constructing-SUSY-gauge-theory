# B02: a connected physical-mass pressure criterion for the raw two-row IR tail

This companion to the [local graded sharp-window comparison](b02_graded_sharp_massless_ir_window_0442.md) reduces the missing near-zero two-row term to an integrated *original* mass response. It does not assert the required bound on that response.

Take the true native AP adjoint overlap measure, Wilson weight, smooth positive-type collar and physical D_m=mI+(1−m)D. Write p_m(U) for its nonnegative orientation-normalized Pfaffian and Z_m for the original partition function at that mass and the **same** β=4 log N. Set ℓ_N(m)=V⁻¹ log(Z_m/Z_0), V=N⁴. Unless otherwise stated averages below are always in the original massless sea μ₀. No positive-mass measure replaces it. Let P project to a bounded number of prescribed sites and all their spin/color coordinates.

## Two equivalent routes into the original pressure

For 0<σ<1, native D is normal and Re D=D†D. Complex eigenvalues on the overlap circle appear in conjugate pairs by γ5-hermiticity, with adjoint Kramers multiplicity making the equal singular value groups multiples of four. Exact zero multiplicity is also a multiple of four on the admissible untwisted collar. Thus the physical oriented p_m is the product over singular value groups of [σ²+m²(1−σ²)] raised to one quarter of the corresponding multiplicity (σ=1 contributes one), and has nonnegative coefficients in m². Equivalently, on μ₀-almost every U, which is invertible because p₀=0 at singular U,
  log(p_m/p_0) = ¼ Σ_j log(1 + m²(1−σ_j²)/σ_j²).
For a two-row original raw skew minor, all exact zero sectors vanish, since two insertions cannot saturate four or more zero Grassmann coordinates. Thus there is no missing singular-support distribution when representing the two-row answer by original μ₀ and the inverse.

One simple bound uses J_N=(∂_{m²} Z_m at 0)/(V Z_0). Differentiating the finite polynomial, its regular-sector term is ¼ V⁻¹ E_0 Σ_j (1−σ_j²)/σ_j², and possible exactly singular-sector contributions to J_N are nonnegative. For any 0<s<1/2, translation invariance assigns the expected full trace per site to a fixed site. Using σ^-1≤sσ^-2 at σ≤s and the finite support of P, we obtain
  E_0 Tr(P 1_{0<|D|≤s} |D|⁻¹ P) ≤ C_P s J_N/(1−s²).
One can sharpen J_N by holding the domain p₀>0 fixed in the auxiliary numerator before differentiation. That regular-support derivative is exactly the regular trace above and drops the nonnegative exact-zero-sector term. The local count already bounds its portion σ≥s by C(1+β⁻¹s⁻²+N⁻⁴s⁻²), by Stieltjes summation. Neither estimate bounds the lower portion.

A weaker, connected criterion avoids asking for a derivative bound. Since μ₀ has no mass on p₀=0, E_0(p_m/p_0) integrates only over p₀>0 and is ≤Z_m/Z_0. Jensen therefore gives
  E_0 log(p_m/p_0) ≤ log(Z_m/Z_0),
without dividing by p₀ where it vanishes or losing zero-sector sign. For q∈[1,2), the nonnegative scalar integral
  ∫₀^∞ m^(−q−1) log(1+m²/σ²) dm = π σ^(−q)/[q sin(πq/2)]
follows by integration by parts. For σ≤s≤1/2, restricting m∈(0,s] and using 1−σ²≥3/4 still lower bounds a fixed positive multiple of σ^(−q), by scaling m/σ and retaining t∈(0,1]. Integrate the nonnegative series and apply Jensen to get
  (1/V) E_0 Σ_{0<σ_j≤s} σ_j^(−q) ≤ C_q ∫₀^s ℓ_N(m) dm/m^(q+1).
By translation invariance and compression Jensen the same controls the q-th moment of ‖P 1_{0<|D|≤s} D⁻¹ P‖ up to C_{P,q}. This holds for arbitrary uniformly bounded gauge-dressed source rows on P at the actual prescribed β. No independence of sources and eigenvectors is needed.

## What this isolates

For the degree-one reflected test and the vanishing window s_N=β^(−b), any estimate ℓ_N(m)≤A_N m^(1+η) on 0<m≤s_N with A_N s_N^η→0 supplies the missing raw two-row term. A degree-one gauge dressing can be included in the near-cut comparator if it depends on a fixed positive-half link patch and has a uniformly Lipschitz, bounded gauge-covariant coefficient. Keep that positive-half function literally unchanged on the reflected-copy reference; its reflected negative-half coefficient changes by at most C ε_R in the local comb gauge. This adds C m⁻¹ E ε_R to the known two-row valence comparison and does not alter scale choice. No uniform unfiltered positivity is claimed for all bounded Borel dressings. The pressure condition may be checked by a summable dyadic bound on ℓ_N(2^-j s_N)/(2^-j s_N), rather than analytic second derivative, because ℓ_N is nondecreasing. In combination with the local sharp-window RP result it gives an unfiltered reflection lower bound tending to zero for the fixed-support bounded degree-one tests to which that comparison applies. It does not automatically treat four-row exact zero saturation or degree ≥2. The connected criterion also works if every p_m in the numerator is obtained by changing only the σ≤s_N factors at fixed U; then the unremoved hard massive pressure is absent, but the auxiliary soft numerator must itself be controlled in the original Wilson and Pfaffian normalization.

A pressure bound with an additive m-independent error per volume, however small in N, is not enough for this integral. Nor does an expected mode count O(s⁴+β⁻¹) supply it. One can have a spectral fraction β⁻¹ with σ=β⁻¹, in quartets, causing O(1) in the raw inverse first moment but only O(β⁻¹ log β) per site in its log determinant. This is a limitation of the available spectral inequalities, not an example from the native gauge measure. The next genuine step is a power-law upper control, or localized signed cancellation directly in the low band.
