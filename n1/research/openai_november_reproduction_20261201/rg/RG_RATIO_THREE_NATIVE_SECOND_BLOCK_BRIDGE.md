# Same-history bridge for a second straight blocking step

Use the [native first-block pivot disintegration](RG_FIRST_BLOCK_FRESH_PIVOT_MATCH.md) on three consecutive length-three edges. Freeze their exterior and write \(H_j=C_j\exp(X_j/\sqrt\beta)\), with \(C_j\) the actual three staple-derived centers. The length-nine holonomy is the exact product \(H_1H_2H_3\). In the product-center chart its rescaled tangent \(Y\) is \(\sum_j R_j X_j+O_{L^2}(\beta^{-1/2})\) on a fixed strong-staple patch, with \(R_j\) the suffix-center inverse adjoint rotations. This is the first BCH estimate on the localized pivot scale, extended by the tail control of the conditional pivot law. All center rotations are measurable in the same exterior.

Under the first-step positive-sea estimates, the conditional scaled increments converge to independent isotropic Gaussians with variances \(\sigma_j^2=\beta/\kappa_j\) in each coordinate (or compare to this moving Gaussian before taking a limit). The limit therefore has \(S=\sum_j\sigma_j^2\) in each coordinate, and on increments \(Z_j=R_jX_j\) conditioned on \(Y=y\) its law has
\[
 \mathbb E(Z_j\mid y)=\sigma_j^2 y/S,\qquad
 \operatorname{Cov}(Z_i,Z_j\mid y)
 =(\delta_{ij}\sigma_i^2-\sigma_i^2\sigma_j^2/S)I.
\]
On the fixed patch this is an averaged conditional TV comparison: use \((Z_1,Z_2,Z_3)\mapsto(Z_1,Z_2,Y)\), a local BCH chart with Jacobian converging uniformly to one on scaled compact sets. Product-Gaussian smooth densities and tail tightness give joint TV convergence, and joint TV controls conditional TV averaged over the actual coarse marginal. The bridge can be read in the two free coordinates \(Z_1,Z_2\); its full three-coordinate representation is supported on the affine constraint, which is nonlinear at finite \(\beta\). Do not compare singular measures on different fibers before using the common chart.

If each \(\kappa_j/\beta\to6\), then \(S\to1/2\) and the bridge covariance tends to \((\delta_{ij}-1/3)I/6\). The length-nine variance thus differs from a single freshly sampled \(I/6\) pivot. Given all of the actual \(H_j\), the second holonomy has zero conditional variance exactly. A second noise layer can be auxiliary, but must supply the bridge and preserve the first history, rather than independently resample a retained edge. The argument neither aligns random centers with the auxiliary action nor supplies signed source bounds through a growing sequence of blocks.
