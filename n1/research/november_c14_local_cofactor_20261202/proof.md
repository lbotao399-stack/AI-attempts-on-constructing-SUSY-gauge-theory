# Sharp saturation and low-mode cofactor bounds for the original Wilson–Majorana source polynomial

Scope: C14/C18 analysis and cross-review of #145 / PR #280, not an ownership claim or score request. Li Botao (human project owner); ChatGPT internal research lane. Main input 2bc49aaff6fcbe8e9540c05a3938772989327073. #145 and #153 have active parallel Gemini packets (#280 and #278). Do not replace either owner or write in their scopes without coordination.

## 1. What saturation means and does not mean

Take the original ordered Berezin integral at fixed gauge field U. Write A=C D_W(m), dimension 2n=12V, antisymmetric over C, and use the original orientation with unit-modulus Pf(C). For any original source polynomial P, including operator products, repeated marks, external-source contacts, or extra Grassmann variables, keep its order and all coefficients in

    I_A(P) = integral d_C psi P(psi) exp(-psi^T A psi/2).

Put K=ker A, dim K=r=2nu, and choose any orthonormal coordinate splitting K ⊕ W with K first. Since A is skew, K has zero cross block, and the skew block A_W on W is nonsingular. If Pi_K P denotes the coefficient of the ordered top K volume in P (including any external ordering signs), exact Berezin extraction gives

    I_A(P) = orientation factor × [top_W] ((Pi_K P) exp(-psi_W^T A_W psi_W/2)).

The orientation factor is nonzero and includes the coordinate-Berezin determinant and Pf(C)^(-1). It is independent of P. For each external tag coefficient this equality is the necessary and sufficient nonvanishing criterion: the top K component must exist AND survive the complementary Gaussian contraction. Having degree at least r by itself is never sufficient; even a nonzero top K component can contract to zero on W. For fixed-degree d P, only the (2n-d)/2 power of the Gaussian 2-form contributes, if that power is a nonnegative integer.

More explicitly, take the decomposable degree-d mark P=(F_1 psi)...(F_d psi) for rows of F. Zero if rank(F|_K)<r. At d=r, the original coefficient is the orientation sign/phase times det(F|_K) Pf(-A_W), and is nonzero exactly when the determinant is nonzero. If d>r and rank(F|_K)=r, make an invertible row change putting all K-dependence into the first r rows. Remaining rows G have zero K-columns, so Pi_K P is the nonzero top-K determinant times those ordered rows on W, divided by the row-change determinant. If d is even, survival is equivalent to Pf(G A_W^{-1} G^T) ≠ 0; the inverse is only on the nonsingular complement, and the division-free formula above is primary. For d=2n all rows independent, this recovers full saturation. At r=0 use the empty top coefficient.

**Precise cross-review.** In PR #280 head 085e02ba8ee538ee36cd33da09bffbf7f9bf0789, file n1/research/cliff40_20261126/11/source_radius_transport_and_saturation.md, §4.2 after Eq. (48), replace the universal “terms |I| >= 2nu remain smooth, non-zero” by “remain nonsingular as polynomials; some can be nonzero, governed by the top-kernel/complement criterion.” A finite conditional theorem or Lean certificate for an algebraic surrogate does not imply universal nonvanishing in the actual coefficient dictionary. The obstruction here is for the original unblocked source; no vanishing of a particular blocked coordinate coefficient is asserted without its exact source map.

**Original compact countercheck, not a new toron.** The 8-zero-mode temporal holonomy already appears in PR #157 (dcca26f87e9dd50114da3be53f0aa06591ec14cc, n1/research/cliff40_20261126/18/terminal_normalization.md) and is credited by PR #278. In an equivalent seam-only gauge, all links are identity except the same temporal seam holonomy P=diag(i,-i) at every spatial site. It is flat, and Ad(P)=diag(-1,-1,1). Multiply by the physical antiperiodic spin seam: colors 1 and 2 become periodic, color 3 remains antiperiodic. At m=0, Re D_W=W=1/2 sum_mu (T_mu-1)^*(T_mu-1), so D_W psi=0 forces covariant constancy and then the kinetic term also vanishes. The kernel comprises arbitrary constant charged spinors, dimension eight. Eight charged component marks at one site restrict to a basis of K*, while eight neutral components at two sites restrict to zero. The latter mark is nonzero as an exterior monomial of degree eight but has exactly zero original generating coefficient on this background. If a covariant neutral source is needed, project onto the based Polyakov-loop axis; it is nonzero on this fixture. Neither this check nor the rank statement repeats the archived noncommuting small-curvature negative Pfaffian in #198, the relative one-link sublevel estimate in #199, or the defect-sign factorization in #196.

## 2. Sharp complementary-singular-value source bound

Let lambda_1 >= ... >= lambda_n >= 0 be one value from each equal Takagi pair of singular values of A. For a list of 2p rows F, set G_F = sqrt(det(F F^*)). Then

    |I_A((F_1 psi)...(F_(2p) psi))| <= G_F ∏_(j=1)^(n-p) lambda_j.             (S)

Proof: if G_F=0 the mark is identically zero. Otherwise by a unitary Grassmann change and a row QR decomposition the insertion is G_F in modulus times an ordered coordinate wedge. Its integral is a single complementary skew Pfaffian, not a sum over minors. The complementary skew matrix is a congruence compression of A by an isometry; its individual singular values are bounded by the corresponding singular values of A by the min–max characterization (left and right partial isometries have norm one). The Pfaffian modulus is the square root of the product of those complementary singular values. This proves (S); equality occurs when orthonormal source rows saturate the p weakest Takagi pairs. The maximum over orthonormal marks is therefore exact, including every rank-deficient case. The older original-law source bound (9) in n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md uses the same Gram argument with the coarser factor ||D_W||^(n-p); the ordered product in (S) refines it without a new regulator.

For epsilon>0 define the pointwise positive envelope B_eps(U)=∏_j max(lambda_j,epsilon). This is an analytic-proof weight, not a replacement measure. From (S), each 2p-row coefficient costs at most B_eps epsilon^(-p) G_F. This keeps exact kernel coefficients and never divides by a physical pointwise Pfaffian. For any finite full row list and individual radii rho_a, sum over ALL even subsets J to obtain the same bound times

    sum_(J even) sqrt(det(F_J F_J^*)) ∏_(a in J) (rho_a/sqrt(epsilon))
    <= ∏_a (1 + rho_a ||F_a||/sqrt(epsilon)).

Additional explicit source-only contact polynomials multiply in the coefficient norm; arbitrary finite polynomial insertions, including coincident repeated marks, are expanded tag by tag into original row products and subjected to (S). This is an upper estimate, not a deletion of terms. External spectator suprema can be included in the same coefficientwise bound; the exact sign in the vacuum remains unchanged.

**Same-law cutoff bound, not physical-scale uniformity.** Let m>-1 real, m_+=sqrt(m^2+epsilon^2), Delta=m_+-m>0. The exact Wilson identity along the original mass coordinate is

    D_W(m_+)^* D_W(m_+) = D_W(m)^* D_W(m) + 2 Delta W + epsilon^2 I.

Here W>=0 is the four-dimensional Wilson hopping Laplacian. Since C is unitary, the D_W singular pairs equal those of A. Ordered eigenvalue comparison gives B_eps(U) <= det(D_W(m_+)^* D_W(m_+))^(1/4), which is the positive oriented Pfaffian at m_+ (positive mass gives invertibility all along the positive ray; Wilson gamma5-Hermiticity makes det D_W real, and continuity from large mass gives det D_W>0 and fixes the oriented Pfaffian sign). After the original gauge integration, the signed transfer comparison at identical coupling and the original unfluxed AP seams, with the ordinary trace (same file, Eq. (5)) yields

    (∫ B_eps(U) dmu_g(U)) / Z_m
       <= Z_(m_+) / Z_m <= ((1+m_+)/(1+m))^(6V).

This supplies an explicit signed bound without an absolute-to-signed denominator assumption at finite cutoff. It incurs a fine-volume cost and does not verify PR #278's localization conditions, PR #280's uniform terminal hypotheses, or uniform physical source radii. For negative m, the bound does not become small by taking epsilon→0: Delta tends to 2|m|. One must prove localization or cancellation of the complete original-law comparison factor to claim C14.

## 3. All-background upper count of low singular pairs

On the original rectangular torus of side lengths L_mu, let N_D(eps) count singular directions of D_W(m) with singular value <= eps, including multiplicity. If s=eps-m<0 the count is zero. Otherwise on the corresponding right singular subspace every unit v satisfies <v,Wv> <= eps-m by Cauchy–Schwarz and Re D_W=m+W. Min–max gives N_D(eps) <= N_W(s).

For tau>0, the exponential of W has the compact walk expansion e^(-4 tau) e^(tau sum_mu(T_mu+T_mu^*)/2). Each oriented return path in the trace has spin-color weight of modulus <=12 (unitary transport and seam sign); replacing it by 12 is the periodic free scalar walk. Nonreturn traces vanish. Thus the trace bound and the elementary Fourier estimate 1-cos(2pi k/L)>=8 min(k,L-k)^2/L^2 give

    N_D(eps) <= 12 e^(tau s) ∏_mu [1 + L_mu sqrt(pi/(8 tau))].

Indeed the positive sum over k>=1 of e^(-8 tau k^2/L^2) is at most its decreasing-function integral from 0. For s>0 choosing tau=2/s gives N_D(eps) <= 12 e^2 ∏_mu(1 + L_mu sqrt(pi s)/4). For s=0 send tau→infinity. This is deterministic and uniform in original compact backgrounds, including rough and winding sectors. The number of modified Takagi pairs in B_eps is at most N_D(eps)/2; if 0<epsilon<=Lambda then B_Lambda/B_eps <=(Lambda/epsilon)^(N_D(Lambda)/2). At m=O(-g^2) and epsilon=O(g^2) on an N^4 torus with logarithmic running it bounds the fraction of low directions by O(1/log^2 N), not the count by O(1), and proves no local source overlap or sign-weighted probability.

## Pinned donor and verification scope

- November QCD proof/YM/Massive/Finite/Minors.lean, minor_value, lines 63–82, at 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7 (blob e3caab7b7ef4d3595fdde518894ede48c0d3bd41) is the division-free complementary-minor strategy for a Dirac insertion. The proof above uses a skew Pfaffian and does not identify the regulators.
- November chiral GaugeFieldConstruction/ContinuumIngredients.lean, BareMeasurementsOnOnePath.on_elected, lines 157–166, at 986dd35e0c0c930b90b0cd5886fb066ff7126be0 (blob 945292c07d2f59a1e20000480b39327016a38b59) requires a lower bound on the chosen vacuum screen on the same history and pairwise-disjoint compact query supports; it is not a contact-complete C14 theorem. Neither deterministic singular count nor a vacuum at an auxiliary shift substitutes for that physical hypothesis.
- Attested verification: exact integer V8 replay of 256 exterior projections, 180 Gram-bound fixtures with 540 envelope checks, four nontrivial equality cases, and the 4^4 original thermal seam 8-dimensional kernel. The replay tests the finite algebra and graph only. No fresh Lean build; an independent internal AI review checked the singular-value compression, Eq. (5)'s signed scope, donor hypotheses and walk estimate. No external human review was performed.
- Acceptance: the cofactor and saturation component is unconditional for the original finite gauge measure and every original source degree. No proof yet of a physical-resolution IR/source bound on the same actual tuned history, a uniform full-source radius, or the required signed terminal-screen and continuum/volume result; C14/C18 remain open, zero score change.
