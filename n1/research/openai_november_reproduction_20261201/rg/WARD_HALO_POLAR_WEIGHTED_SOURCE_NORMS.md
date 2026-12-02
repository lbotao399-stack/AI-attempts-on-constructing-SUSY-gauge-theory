# Current-weighted endpoint criterion for the saturated halo term

In the exact [full-spin cofactor repair](HEAVY_GLOBAL_ADMISSIBILITY_OBSTRUCTION.md), let \(H=PKP\) with \(K\) the undivided native cofactor on the halo; set \(u=PL_+^{-1}F\), \(v=PL_-^{-1}G\) for complete local source rows. Then
\[
|u^\dagger H v|\le
\left[u^\dagger(HH^\dagger)^{1/2}u\right]^{1/2}
\left[v^\dagger(H^\dagger H)^{1/2}v\right]^{1/2}.
\]
The polar partial isometry proves this at singular \(H\) as well. It is equivalently block positivity of the two moduli and the mixed cofactor. For a finite roster of source columns retain all signs and contacts inside the paired contraction, then apply Hilbert–Schmidt Cauchy–Schwarz over matched columns. With a common positive multiplier \(w\) the integrated error is bounded by the geometric mean of the two positive endpoint integrals, times the fixed scalar repair factors. If the integration multiplier is signed, use its absolute value here while keeping the original signed vacuum normalization for the final comparison. The test compares the geometric mean to the actual propagated-current signal; it does not require separate global halo operator or rank bounds.

The repaired inverse has uniformly summable exponential kernels. Cauchy–Schwarz on each row followed by the column sums gives
\[
\|PL_\pm^{-1}F\|^2\le C\sum_x e^{-c\,d(x,\mathrm{halo})}\|F_x\|^2 .
\]
Reserve half the column exponent to sum over the halo, bounding it by the sum over the full lattice. There is no halo cardinality factor. This geometric localization does not bound the cofactor moduli paired with those vectors. A finite-radius approximation to \(L_\pm^{-1}\) changes the endpoint vectors by exponentially small absolute norms; bounding the induced error still requires the cofactor-weighted moduli at the original normalization.
