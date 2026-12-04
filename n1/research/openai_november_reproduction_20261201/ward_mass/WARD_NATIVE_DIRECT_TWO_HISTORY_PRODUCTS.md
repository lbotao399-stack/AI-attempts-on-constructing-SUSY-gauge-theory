# Direct native two-history Ward products without self-pair bias

At the original m=-1/2, beta=4 log N and t=N/3, use oriented unnormalized marks, including both AP orientations and every original contact. In the [native spin dictionary](WARD_HEAVY_DIAGONAL_ORIENTATION_NOGO.md), take
\[
F=(p,q_+,q_-,D_+,D_-,u_+,u_-)
\]
where \(p\) is the vacuum and \(u_\pm\) denotes the full central reading formerly called \(p_\pm(t)\). Currents and derivatives here are undivided by the vacuum. For an independent native path, let \(X\) be the entire raw vector times its exact path weight and a fixed positive pilot scale. The mean \(\mu\) has the same positive proportionality for every coordinate; apply any unbiased path controls to the whole vector. Positive vacuum remains a separate acceptance clause.

The two quantities (up to the corresponding shared positive square) are the quadratic forms
\[
Q_P(\mu)=-q_+D_- - q_-D_+,
\quad Q_\delta(\mu)=u_-(q_++D_+) + u_+(q_--D_-).
\]
Thus \(Q=\mu^TM\mu\) for a fixed real symmetric \(M\), with off-diagonal entries half the indicated monomial coefficients. The mixed readings remain explicit. This is the direct test, not an inference from the four diagonals.

## Unbiased reuse of independently sampled histories

Within a block of \(n\ge2\) independent complete histories use
\[
 \widehat Q=\frac{1}{n(n-1)}\sum_{i\ne j}X_i^TMX_j
 =\frac{(\sum_iX_i)^TM(\sum_iX_i)-\sum_i X_i^TMX_i}{n(n-1)}.
\]
Exclude every self-pair. This is not replacement by an independent gauge law within a history or by the product of conditional currents. Shared gauge noise **within** \(X_i\) is retained. An average of \(X_i^TMX_i\) would add \(\operatorname{Tr}(M\Sigma)\), and a squared sample mean would add \(\operatorname{Tr}(M\Sigma)/n\), where \(\Sigma=\operatorname{Cov}(X)\). Either bias can have an arbitrary sign.

Write \(\xi_i=X_i-\mu\). The centered estimator is the sum of \(2n^{-1}\sum_i\mu^TM\xi_i\) and \(2[n(n-1)]^{-1}\sum_{i<j}\xi_i^TM\xi_j\). The terms are orthogonal: each mixed product sharing one history has a different independent centered history; identical unordered pairs give the trace term. Hence exactly
\[
 \operatorname{Var}(\widehat Q)
 =\frac4n (M\mu)^T\Sigma(M\mu)
   +\frac{2}{n(n-1)}\operatorname{Tr}(M\Sigma M\Sigma).
\]
Compute the estimator with running sums; there is no quadratic solve count. The second variance term is nonnegative even for indefinite \(M\). Well-centered directions have a genuinely smaller quadratic-noise floor; indefinite signs are not certified by positivity of this variance expression.

## Simultaneous finite-cutoff acceptance

On data independent of all test blocks, certify \(\Sigma\preceq\Gamma\) and a simultaneous raw mean region \(\mu\in\mathcal C\) with the native [twin confidence construction](WARD_NATIVE_TWIN_CONTRAST_CONFIDENCE.md), extended to this finite vector. In a pilot-frozen basis with per-coordinate variance upper bounds \(v_i\), one safe matrix is \(d\,\operatorname{diag}(v_i)\), rotated back; a tighter independently validated matrix is allowed. For example if \(\mu\in\mu_0+L\{z:\|z\|_2\le1\}\) (enclose any joint box with its ellipsoid), set
\[
 B_M=\|\Gamma^{1/2}M\mu_0\|_2+
             \|\Gamma^{1/2}ML\|_{2\to2},\qquad
 V_M= 4 B_M^2/n+2\operatorname{Tr}(M\Gamma M\Gamma)/[n(n-1)].
\]
The second dominance follows from \(\Sigma\otimes\Sigma\preceq\Gamma\otimes\Gamma\) tested against the matrix vectorization. This argument needs no commutation and permits the actual signed covariance. With exact arithmetic, Chebyshev gives one-block error probability at most 1/4 at radius \(2\sqrt{V_M}\). The same conclusion for computed values adds a deterministic arithmetic tube \(e_M\) for the actual pair estimator. E.g. if \(\|X_i\|_2\le C\), \(\|\widetilde X_i-X_i\|_2\le e\) uniformly, use \(e_M=\|M\|(2Ce+e^2)\); preserved contrast/entrywise tubes can be sharper.

Take odd \(b\) independent blocks, evaluate both forms on each, and use coordinatewise medians. Each failure probability is at most \(e^{-b/8}\) by Hoeffding on the block failure indicators. Add the separate initial confidence failure and positive-vacuum failure budgets, and use a union bound for the two forms. With outward radii, an upper endpoint below zero for \(P\) and a lower one above zero for \(\widehat\delta\) certify both *finite-cutoff* original signs with the stated confidence. Trial directions and any controls must be trained independently of the test blocks. A block shares each path across both forms and marginal acceptance is still simultaneous by the union bound. No theorem for every cutoff follows from one finite measurement.

The exact replay runs 3,454 comparisons and checks bias, orthogonal variance, a degenerate example with true product zero and nonzero same-history product, and an indefinite quadratic-form sign reversal under incorrect self-pairing. All fixtures are synthetic; no native signs or score change are claimed.
