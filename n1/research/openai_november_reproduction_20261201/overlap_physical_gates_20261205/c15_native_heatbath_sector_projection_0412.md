# C15: exact sector projection and the ceiling of local pressure control variates

Work in the actual terminal law mu at the fixed tilt and physical cutoff, with the original clock and marks. Let E_l be conditional expectation over a single native link, holding every other link fixed. It is the orthogonal projection in L²(mu) on the corresponding exterior sigma algebra.

## Local sector identity

For each fixed exterior the full admissible fiber for the missing SU(2) link is an intersection of open geodesic balls in S³ of radius b<pi/2: each incident plaquette is a left/right isometry of the link or its inverse. This uses extents for which no plaquette contains the same link twice. Between any two admitted values the shortest arc stays in every ball, since its positive sine-interpolation coefficients sum to at least one and the center dot product of either endpoint exceeds cos b. All Wilson kernel gaps remain open along this admitted arc. Exact overlap index I is therefore constant on the full fiber; this argument does not require nonvanishing Pfaffian along that arc. Hence for functions of I, E_l(F(I) h) = F(I)E_l h and each exact heatbath coboundary (I_op-E_l)h has zero conditional expectation given I, also given |I|. The ordered clock can be kept unchanged; it need not be reversible as a full scan.

For centered real even structure and pressure marks G,L, replace them with R_G=G-sum_l (I_op-E_l)h_l and analogously R_L. Their conditional means on |I| are unchanged. The desired sector covariance is bounded by ||R_G||_2 ||R_L||_2. Trial measures, mass floors, or source modifications are not needed in this inequality. For any finite dictionary of actual centered coboundaries H_j, with Gram A_jk=<H_j,H_k> and b_j=<L,H_j>, the optimal squared pressure residual is ||L||²-b^T A^+ b. Kernel directions of A are identically zero trial combinations, so b belongs to its range.

## Infinite-dictionary ceiling

Let M be the closed span of all native single-link coboundaries at this fixed cutoff. Precisely

    M^perp = intersection_l ran E_l = ker sum_l (I_op-E_l).

The first equality follows by self-adjointness of E_l; the second by the nonnegative quadratic form sum_l||(I_op-E_l)f||². Accordingly the infimum over all dictionaries of the residual norm is ||Pi_(M^perp) L||_2. Since all index observables lie in M^perp, this is at least ||E[L|I]||_2 (and hence also at least the norm of the even projection). This distinction matters: coercivity or perfect approximation inside local fibers does not itself remove terminal pressure regression between components.

With one explicit additional hypothesis, this invariant subspace can be described geometrically. Suppose a given connected open region of strictly admissible links has law of strictly positive density for product Haar almost everywhere there. For an invariant f, on each product box contained in the region, conditional-measurability off every one link implies that f is constant a.e. on the box. Indeed positivity gives equivalence of null sets there with product Haar; use Fubini, or commute the coordinate-wise *product Haar* averaging projections on that box (this is a proof of a null-set statement, not a change to the native heatbath). Overlapping product boxes have positive volume, so the box constants agree along a finite chain between any two points. A countable cover establishes constancy a.e. on the open connected region. If such regions exhaust the native support a.e. and there are no native moves between distinct regions, the invariant subspace consists exactly of component functions. Otherwise this last identification is not assumed; in particular positivity sets of collar factors or other terminal weights must be checked and index labels alone need not classify components.

A physically meaningful next certificate is a quantified native component/sector pressure residual, or a finite Gram capture with error small enough at beta=4log N under the unchanged terminal measure. The exact identities above neither furnish this error nor assert irreducibility across sectors. No score change.
