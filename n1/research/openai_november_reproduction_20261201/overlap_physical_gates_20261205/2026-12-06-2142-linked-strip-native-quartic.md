# B08.5: an exact linked-strip native source quartic

This is a fixed-chart extension of the nonzero width-one native conditional quartic. Vary r parallel oriented spatial \(\mu\)-links, with starts consecutively spaced in one transverse spatial direction \(\nu\), and hold the AP identity exterior fixed. Take r fixed, no wrap, and the same small symmetric admitted chart and native positive normalized measure. Write \(T_a=-i\sigma_a/2\). At quadratic order a plaquette contributes \(e_p=|\sum_\ell s_{p\ell}\theta_\ell|^2/8\) with the usual oriented signs. Each variable link has six plaquette incidences, and precisely consecutive variable links share one plaquette, appearing with opposite orientations. For each color the exact chart Wilson Hessian is therefore
\[
 H_r=\frac14(6I-A_{\rm path}),
\]
with least eigenvalue at least 1. This in particular verifies the injective curl condition, not just formal gauge-fixed nondegeneracy. The exterior and link selection are strict finite chart assumptions.

Use the same width-one actual source convention and test field as in the independently audited one-link calculation: an unnormalized bounded AP cosine, two color-1 and two color-2 dual spinors in the \(C\gamma_\mu\) pairing, ordered Grassmann variables \(\zeta_1,\zeta_2,\chi_1,\chi_2\). Every same-direction link has the same leading two-leg source vertex by translation of the actual free sign divided difference. Only color generator 3 contributes on this restriction. Hence the complete linked chart gives
\[
 [\zeta_1\zeta_2\chi_1\chi_2]\;\beta\Gamma_4
   =-\frac{1}{4M^2}{\bf1}^T H_r^{-1}{\bf1}
     +O_r(N^{-1}+\beta^{-1}).
\]
The off-diagonal matrix elements are real physical covariance terms in the exact conditional expansion, not products of artificial independent link laws. Connected higher source sectors remain controlled as in 20:42 for each given r.

Put \(\rho=3-2\sqrt2\). To solve \(H_r y={\bf1}\) set \(y_0=y_{r+1}=0\). Then \(y_i=1-(\rho^i+\rho^{r+1-i})/(1+\rho^{r+1})\), and
\[
 {\bf1}^T H_r^{-1}{\bf1}
 =r-\frac{2\rho(1-\rho^r)}{(1-\rho)(1+\rho^{r+1})}.
\]
For two adjacent links this is \(8/5\), not \(4/3\) from treating them independently: the coefficient is \(-2/(5M^2)\) rather than \(-1/(3M^2)\). The infinite interior inverse of the corresponding tridiagonal Hessian has kernel \(\rho^{|i-j|}/\sqrt2\), obtained by the same recurrence and unit point-source jump. The normalized coefficient's *ordered* large-strip limit approaches the per-link value \(-1/(4M^2)\), whereas independent links give \(-1/(6M^2)\). This order means first the conditional asymptotic at fixed r, then r→∞; it is not a uniform growing-chart asymptotic. The recurrence closed form passed exact BigInt checks against rational boundary-value elimination in \( \mathbb Q(\sqrt2)\) for each \(1\le r\le96\). Independent audit confirmed the Hessian factors, plaquette orientations and no sign or volume change in shifted kernels.

This directly computes a link correlation contribution to an original conditional native fermion source observable. No ambient effective quartic, renormalized soft-mass control, or score increase is inferred.