# Exact hard pressure subtraction in original C14 units, and what the known denominator can support

Native compact admitted adjoint AP overlap D, original physical mass D_u=u+(1−u)D, actual terminal P=Q*Q and t~N^-1, source rank r fixed. q_u is the true raw positive AP top Pf and Z_t(u) its integral with original compact Wilson/collar weights w. All statements hold on a fixed gauge event retained at both masses if desired. This formalizes the hard subtraction needed after X3_OVERLAP_AMBIENT_WEAK_TILT_AND_HARD_PRESSURE_BARRIER.md. It supplies a positive normalized diagnostic and finite counterterms, but not an ambient bound from the current pressure data.

## Exact pointwise split and comparison laws

Let 0<m<u<1, δ=u²−m², bare singulars ρ_j (count all complex multiplicities and AP modes), h_j=m²+(1−m²)ρ_j². Choose an actual spectral cutoff Λ_N with real-compatible selector θ_j∈[0,1], e.g. 1_{ρ_j≥Λ_N} or smooth supported above Λ_N and equal to one above 2Λ_N. Define
  H(U)=(1/4)Σ θ_j log[1+δ(1−ρ_j²)/h_j],
  S(U)=(1/4)Σ (1−θ_j) log[1+δ(1−ρ_j²)/h_j],
  T(U)=(1/2)log |det(I+t Q D_u^-1 Q*) / det(I+t Q D_m^-1 Q*)|.
Exact GW eigenmode splitting and finite-rank Pf determinant lemma yield q_u/q_m=exp(H+S+T), including through exact bare D zero at physical m>0. Both positive mass Pf orientations are the original one by accretivity. Terminal change obeys |T|≤Cr log(u/m) by the exact screened derivative of X3_OVERLAP_DISTRIBUTED_MASS_TILT_AND_LOW_COUNT_LIMIT.md; it can instead be compensated exactly as written.

The pointwise compensated quantity
  Z_soft = ∫ q_u exp(−H−T) w
satisfies **exactly** Z_soft/Z_t(m)= E_{ν_t,m} exp(S). Hard-only compensation gives E_{ν_t,m} exp(S+T) (the true unchanged-source comparison at the two masses), and its controlled terminal factor is constant for u/m fixed but only a polynomial bound for u/m growing. In both cases original augmented τ is retained as the base probability, the spectral subtraction being a diagnostic; subtracting T does not say that the physical terminal response vanishes. This identity distinguishes the right normalization from subtraction of a scalar hard pressure: for example
  log Z_t(u)/Z_t(m) − log E_{ν_m} exp(H+T)
    = log E_{ν_m^{H+T}} exp(S),
where ν_m^{H+T} is the hard-biased law with density exp(H+T) relative to ν_m divided by its mean. No result currently compares this biased law to the original one strongly enough. Merely knowing its hard partition even exactly does not solve the correlation. An algebra-only illustration: H taking {0,L} equally, S choices (0,log 2) versus (log(1+e^L),0) yield identical E exp(H), E exp(H+S) but E exp(S) respectively 3/2 and 1+e^L/2. This is a structural law distinction, not a proposed lattice gauge spectrum.

## Finite deterministic hard counterterms, with local conditional stability

For u~N^-1, m~N^-2 and Λ_N=N^-1+ε with any fixed ε>0, the hard argument x_j=δ(1−ρ_j²)/h_j is ≤C N^-2ε on its support. Take fixed k_0 with 2 ε(k_0+1)≥4. The exact finite hard counterterm
  H^{[k_0]} = Σ_{k=1}^{k_0} (−1)^(k−1) δ^k/(4k) · Tr[θ(|D|) ((I−|D|²)/(m² I+(1−m²)|D|²))^k]
obeys |H−H^{[k_0]}| ≤ C V (C N^-2ε)^(k_0+1)=O(1), uniformly over *all* admitted histories. Alternating truncation furthermore provides certified one-sided bounds (even truncation below the exact log, odd above). These are original physical spectral traces, not bare free coefficients; same gauge history is essential. Thus finitely many exact hard response coefficients suffice for bounded-error normalized soft pressure, if that remaining observable can be estimated.

A nontrivial native local stability fact holds for a smooth θ with transition radius Λ_N. For two admitted fields differing in J fixed-size marked cores, the exact gapped sign difference gives ||D_U−D_V||_1≤C J: each fixed-rank Wilson update is tested against the two complete donor resolvents and their integrable gap envelope, with no overlap inverse at either field. Mirsky's ℓ¹ singular value comparison and scalar Lipschitz bound then give
  |H(U)−H(V)| ≤ C J δ/Λ_N³ .
Indeed derivative in singular radius of θ log(1+x) on its hard support is bounded by C δ/Λ³, including the smooth cutoff transition. This is independent of soft degeneracy and actual source-coldness. At u~N^-1 with Λ_N=N^-a and a<2/3, its cost per local core is o(1), so the exact hard subtraction does not spoil a genuine local e^(-β e J) action comparison at such hard cuts. This does not let one apply a much deeper hard cut near N^-1 without re-estimating the effect (a close to 1 makes the present Lipschitz bound large).

## What ambient pressure does and does not give

The current true normalizer bounds alone give at best, at u~N^-1,
  log Z_soft/Z_t(m) ≤ C V log(2+β) + Cr log(u/m) − inf_U H(U).
Even if H is bounded below by cN² on a controlled typical hard set, this does not beat the extensive upper scale (and that typical event itself needs its own original conditioned weight). Inf_H for a genuinely hard spectral cut need not inherit a pointwise full-spectrum trace lower without a count exclusion. No pressure identity above grants a uniform bound on Eν_m exp(S), and no existing polynomial probability comparison controls the hard-biased law.

A concrete exact payoff if new input arrives: for cutoff Λ_N>c m, every actual mode with ρ≤c m contributes (1/2)log(u/m)+O(1) to S. Thus a genuinely measured bound Z_soft/Z_t(m)≤N^A at u=N^-1 would immediately imply polynomial high-count suppression under ν_m for k≳2A (with conditional versions preserving their same event/measure). At u a fixed multiple of m the same test directly gives the uniform microscopic soft count gate with a constant terminal factor. Current ambient occupation estimates allow only vanishing *fraction* at the relevant scales and cannot furnish either strong bound. Cold conditional families have bounded low rank and hard HS²=O(V), which verifies fixed-factor subtracted ratios there, but their entropy estimates explicitly preclude using them as unproved ambient coverage. No GitHub change or lattice score increase.
