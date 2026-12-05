# Ambient exact augmented-top weak donor occupation from logarithmic mass convexity

Original compact admitted adjoint AP overlap, physical D_m=m+(1−m)D, t~N^-1, actual terminal P_U of fixed rank r, F_{U,m}=D_m+tP_U, positive p_m=Pf(CF_{U,m}). Keep exactly the original Wilson/collar weight; Z_t(m) and ν_{t,m} denote its full top normalization and normalized probability. This is an **unconditioned, genuinely normalized** estimate for the ambient interacting original augmented measure, rather than a near-flat/smooth conditional comparison. It is still far weaker than the repaired row needed for X3.

Fix κ>0, m=κ/N², β_N comparable to log N and V=N⁴. Then
  (m²/V) E_{ν_{t,m}} ||F_{U,m}^-1||_HS² ≤ C [m²+ log(2+β_N)/log N] =: ε_N →0.
At a uniform random native lattice site x, or under a conditional root selection with all site probabilities ≤C/V given field U, for any fixed size coordinate packet E_x and the actual native donor R_U(s)=(H_U−is)^-1, this gives
  E_{ν_{t,m},x} ∫ m² ||F_{U,m}^-1 γ5 R_U(s) E_x*||_HS² ds ≤ C ε_N .
The same estimate permits a different admitted donor history depending on U if its AP H has the native gap and the root sampling bound holds conditional on both histories. No independence of Q, U or donor. An adaptive pivot chosen deliberately to lie at a resonant center need not have that conditional spread; this distinction prevents transfer directly to cold surgery images.

## Proof using actual physical mass, not a scalar vacuum surrogate

For fixed U, q_m has nonnegative coefficients in physical m for fixed actual P, by the exact chiral quaternionic GW factorization in X3_OVERLAP_FINITE_RANK_BRIDGE_POSITIVE_MASS_MOMENT.md (analytic limiting argument includes exact index sectors). Therefore log Z_t(e^x) is convex in x. Compare its derivative at m=κ/N² to the upper slope toward m'=N^-1; their log separation is log N+O_κ(1). The original upper p_{m'}≤(1+t)^{r/2} uses singular interlacing of the mass contraction D_m' plus rank-r tP. The original lower Z_t(m)≥Z_vac(0)≥exp(−C V log(2+β_N)) uses physical positivity and the original raw AP pressure lower by gapped fixed-radial analytic extrapolation on product thermal cap (details in X3_OVERLAP_AUGMENTED_ENTROPY_AND_NEUTRAL_LOW_BAND.md and root absolute pressure proof). Thus
  E_{ν_{t,m}} [m ∂_m log q_m] = ∂_x log Z_t(e^x) ≤ C V log(2+β_N)/log N.
At m>0 each F_m is strictly accretive and the finite-volume derivative identity is literal; no absolute value normalization or continuum interchange is used.

Set B=I+tP, A=B^-1/2 F_{U,0} B^-1/2, G=A*A, L=Q(I−D)B^-1/2, α=t/(1+t). Direct GW gives ReA−G=α L*L. The exact squared physical matrix after B congruence is
  G_m=(1−m²)G+m²I+2m(1−m)α L*L, and q_m is a common positive factor times det(G_m)^1/4.
For 0<m<1/2, differentiate:
  m ∂_m log q_m = (1/4)Tr G_m^-1[2m²(I−G)+2m(1−2m)α L*L]
                 ≥ (m²/2)[Tr G_m^-1 − d/(1−m²)],
since G_m≥(1−m²)G and all trace-tested contacts are positive. (The formula holds on native exact-index fields as well at m>0.) By B congruence ||F_m^-1||_HS²≤Tr G_m^-1, because ||B^-1/2||≤1. Combine with the actual pressure derivative. For the donor estimate sum over x before integration: Σ_x E_x* E_x≤C I from finite packet overlap in the original lattice Hilbert space. Thus sum of the squared column packet norms is bounded by C ||F_m^-1||_HS² ||R_U(s)||², and ∫||R_U(s)||² ds≤C by native Wilson H gap. An integrand trace over spin/color and every AP position is included, not one selectively normalized row.

## What probabilities this actually gives, and sharp outstanding gap

At a spread physical root, the maximal-pole-scaled donor column vanishes in probability: for any h_N>0 the true augmented probability that m²∫||F_m^-1 γ5 R_U(s) E_x*||_HS² ds exceeds h_N² is at most C ε_N/h_N². In particular the donor norm at a typical spread root is o_P(1/m). It does not place positive probability on the earlier repaired free-strength O(1) rows: the usable threshold is still near N², whereas the Peierls interface proof requires very small repaired donor norms (bounded suffices), and the translated root need not remain spread under conditioning on a defect event. This is an exact quantitative normalization gap, not a claimed obstruction to better actual behavior.

Also, if k(U) counts s_j(A)≤c m in the **massless lifted congruent** A above, the low subspace intersected with ker L loses at most r; min-max makes at least (k−r)_+ eigenvalues of G_m at most (1+c²)m². Therefore E_{ν_m}(k−r)_+/V≤C ε_N. This proves that micro-scale modes occupy vanishing ambient fraction under the actual law, but permits k as large as subextensive N^a or even V loglog N/log N, much bigger than the O(1) deep/ O(log N) soft mode necessary at a sufficiently occupied event. To close the earlier pressure gate, one needs normalized low-band information at this much sharper total count or a genuinely local repaired-image control affecting the conditional law, not another extensive pressure slope. No score credit.
