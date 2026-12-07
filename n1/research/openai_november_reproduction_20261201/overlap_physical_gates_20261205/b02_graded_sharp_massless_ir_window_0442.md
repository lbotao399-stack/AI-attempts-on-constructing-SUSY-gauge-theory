# B02: move the small-mass valence comparison to a sharp massless IR window

This controls cutoff-local positive and reflected source words in the **unchanged massless sea**. The propagator is the literal overlap massless inverse above a vanishing cutoff; the low band is not discarded from the sea Pfaffian. Source insertion at zero cutoff, renormalization of growing physical probes, and full graded B02 remain open.

Let D be the canonical AP massless overlap on the N⁴ torus, D_m=mI+(1−m)D, and E_s=1_{|D|≤s}. Expectation E is against the actual unconditioned normalized massless Majorana–Wilson–smooth-collar weight at β=4 log N. Let P be a fixed-rank site restriction (including all spin/color at those sites; the sites may vary with N). A finite bounded family of source words has reflected products with at most 2d rows, d≤3, within this support. Uniformly bounded gauge-link coefficients, orientation and original Majorana ordering stay unchanged.

## Physical local counting bound

Use the pointwise [plaquette low-mode count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2cc12d19ca4668a3838e6a53b731fa3ebd9163ec/n1/research/overlap_adjoint_20261205/plaquette_low_mode_count.md) on the original collar. From the bound by Σ_x(14s²+N⁻²+W(x))², bounded multiplicity of plaquettes in W(x), and E(Q_U/V)≤C/β at the same β, the original mean of the global fraction in E_s is ≤C(s⁴+β⁻¹+N⁻⁴). Translation invariance, including the harmless AP unitary change of seam, identifies the expected spin/color trace at each site with the mean trace per site. Thus
  E Tr(P E_s P) ≤ C_P(s⁴+β⁻¹+N⁻⁴), 0≤s≤1.
No translation invariance of a particular configuration is assumed. For gauge coefficient rows whose supports lie in P, use their sup norm and the same estimate; no independence assumption.

## The covariance comparison

Set R_ε=1_{|D|≥ε}D⁺ (spectral inverse, zero on the omitted eigenspaces) and R_m=D_m⁻¹, with 0<ε≤m≤1/2. Both are normal scalar functions of D; for centered covariance subtract the identical original contact from both. On a nonzero eigenvalue z with σ=|z|, Re z=σ² and |m+(1−m)z|²=m²+(1−m²)σ². Consequently |R_m−R_ε| is bounded spectrally by C/m for σ<ε, by C/σ for ε≤σ≤m, and by Cm/σ² for σ>m. Here the last two bounds come from the exact scalar difference m(1−z)/(z[m+(1−m)z]).

For any normal spectral function f of D, polar decomposition and Cauchy–Schwarz give ‖P f P‖≤‖P |f| P‖. By Jensen on the spectral trace measure of P,
  ‖P f P‖^q ≤ (rank P)^(q−1) Tr(P |f|^q P) for q≥1.
For q=1,2,3 integrate the three scalar bounds against the local averaged counting function. Summing dyadic shells gives, with η=β⁻¹+N⁻⁴,
  E ‖P(R_ε−R_m)P‖^q
  ≤ C_q [m^q(1+|log m|) + m^(4−q) + η ε^(−q)] .
The harmless logarithm is needed specifically in the σ>m bound at q=2. The same shell proof for individual inverses gives E‖P R_ε P‖^q + E‖P R_m P‖^q≤C_q(1+η ε^(−q)). These are deterministic-spectral estimates integrated with the actual gauge law.

Let m=β^(−a), ε=β^(−b), 0<a<b<1/d. Both covariance q-moments through q=d are uniformly bounded and their difference tends to zero in L^d. For each reflected source product of 2j rows, j≤d, expand its finite signed Pfaffian into products of j Wick matrix entries. Telescope a product one entry at a time and apply Hölder with j factors (or put constants in the spare exponents). Multiplying by the fixed charge-conjugation/reflection matrices and bounded gauge coefficients does not change convergence. Therefore the exact sea expectation of each sharply filtered reflected product differs from its valence expectation by o(1), uniformly over any fixed finite family of these words and over bounded linear combinations. Skewness is retained since charge conjugation transposes D and the singular projector is equivariant (D normal). Reflection-order signs are not modified.

Apply the [companion near-cut valence estimate](b02_native_graded_local_valence_defect_0442.md) with a<1/(2d+7). It transfers the vanishing defect to the **massless high-pass covariance** with exactly the same sea and coefficients for that source family. Its odd local gauge-singlet cubic and the two-dimensional span with the constant retain their strictly positive limiting Gram, by the same entrywise comparison. The result does not compare high-pass to the raw massless source polynomial. That comparison still needs low-band inverse-weighted local moments and, for terms with four or more rows, the actual Pfaffian minors saturating exact zero modes. A mode count alone cannot supply these missing contributions. The excluded band is σ<β^(−b), much larger than N⁻¹; it is not a physical-scale cutoff estimate.
