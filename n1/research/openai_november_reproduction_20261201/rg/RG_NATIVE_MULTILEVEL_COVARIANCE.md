# Scale-by-scale covariance transport through original normalized noise layers

Assume the amplitude initiating the normalized RG history is independent of the fresh draws in the subsequent kernels. Keep the actual predictor and tag maps. For two final observables let \(f_i,g_i\) be their exact backward conditional expectations on the full history up through layer \(i\), with \(f_n,g_n\) the originals. The tower identity gives
\[
 \operatorname{Cov}(f_n,g_n)=\operatorname{Cov}(f_0,g_0)
   +\sum_{i=1}^n\mathbb E\,\operatorname{Cov}_i(f_i,g_i\mid\text{history }i-1).
\]
Use real observables or the sesquilinear version. The algebra works even with a common initial signed normalized law. An \(i\)-term is exactly zero if the actual two backward dependency hulls use disjoint fresh link and seed variables at that level. This isolates a true common ancestral part rather than identifying a blocked loop with an unblocked loop. A future amplitude depending on fresh draws can change the normalized kernels and invalidate the product-support step.

For a fixed incoming history, use the same exposure of independent fresh draws for both Doob martingales. Cross terms at unequal indices vanish, so the covariance is bounded by
\[
 \frac12\sum_e(\mathbb E_i|f_i(V)-f_i(V^{(e)})|^2)^{1/2}
                 (\mathbb E_i|g_i(V)-g_i(V^{(e)})|^2)^{1/2},
\]
where the superscript independently redraws just that exposed variable. Indeed each martingale variance increment is the conditional variance of the future-averaged mark in that fresh variable, bounded by its full expected conditional variance by Jensen; the two-sample form gives \(1/2\). Add separate contributions for fresh integration and tag seeds as needed. For link-Lipschitz marks with constants \(L_{f,e},L_{g,e}\) this is bounded by \(C(1+\kappa_i)^{-1}\sum_e L_{f,e}L_{g,e}\), since two independent SU(2) central noise draws have squared quaternion distance expected \(O((1+\kappa_i)^{-1})\) by the radial Haar density. At genuine hard tag switches the exact redraw bound remains valid and retains the jump. In a verified smooth branch, same-noise coupling gives the backward constant \(L_{f,i-1,a}\le\sum_e D_i[e,a] L_{f,i,e}\) for a verified coordinate predictor Lipschitz matrix \(D_i\): left multiplication is an isometry of each quaternion distance. It is not a contraction unless these predictor matrices supply the contraction. Integrating bounds over an initial signed input requires its normalized variation, rather than a signed Cauchy–Schwarz inequality. The actual ancestral covariance and predictor Lipschitz/jump norms remain open.
