# Tight absolute-mark normalization for the physical coupled spectator pair

This reuses the original native signed rows and the same actual heavy restricted exterior of WARD_NATIVE_COUPLED_SPECTATOR_SIGNED_PAIR: \(N=36,\ m=-1/2,\ \beta=4\log36\), active adjacent direction-one links at clocks \(5,6\), aligned frozen source links at clocks \(0,11\). The two active links retain their shared Wilson plaquette and the complete original AP determinant and source contacts. Write \(W\) for their normalized coupled Wilson conditional, and \(F_j\) for each raw signed original row, including vacuum. The target absolute normalizer is
\[
 a_A=\mathbb E_W\!\left[|F_{\rm vac}|+10^{13}\sum_{j=1}^6|F_j|\right].
\]
No assumption on the signs of individual raw rows is needed.

## Exact second moments through degree eight per spectator

Each raw row is the homogeneous polynomial of degree four per quaternion reconstructed in the companion pair certificate. Squaring gives degree eight per link. For \(x=(u,\sqrt{1-u^2}\,n)\) and \(y=(v,\sqrt{1-v^2}\,m)\), the pair angular factor remains \(e^{\beta\sqrt{(1-u^2)(1-v^2)}\,n\cdot m}\). Expand it into powers, but integrate each \((n\cdot m)^\ell\) using its Legendre decomposition. In the coefficient of \(P_p\) the explicit number is
\[
 (2p+1)\frac{\ell!}{(\ell-p)!!(\ell+p+1)!!}
\]
when \(\ell\ge p\) with equal parity, and zero otherwise. This follows from Rodrigues' formula and the beta integral for \(\tfrac12\int_{-1}^1 t^\ell P_p(t)dt\). For any fixed transverse monomials \(n^\alpha m^\gamma\) only \(p\le\min(|\alpha|,|\gamma|)\le8\) contributes, by sphere orthogonality (Funk–Hecke or the spherical harmonic addition theorem). Thus for the entire moment table one needs only nine finite angular Gram columns, however deep the physical Wilson Taylor sum. The resulting radial sums depend on \((|\alpha|,|\gamma|,p)\), not the individual multiindices. All single-angle Gram entries use exact even monomial sphere moments. Keeping \(i+\ell\le L\) in the coupled expansion has the same scalar tail as the first-moment checker, since \(|uv|+|\sqrt{(1-u^2)(1-v^2)}n\cdot m|\le1\). Remaining intervals are directed.

Independent checks lift the constant and each of the seven first-moment polynomials onto the degree-eight table by multiplication with the appropriate unit-sphere equations. Those moments must overlap the original degree-four calculation that used binomial convolution rather than Legendre contraction. The physics stage reconstructs the same \(35^2\) nodes and three off-grid tests, not new operator assumptions.

## From signed moments to the actual absolute reference

For each original source or vacuum row, let \(\mu_j=\mathbb E_WF_j\) and \(b_j=\mathbb E_W F_j^2\). The inequalities
\[
 |\mu_j|\le\mathbb E_W|F_j|\le \sqrt{b_j}
\]
hold even at sign-changing points. Sum with the original positive row weights to bound \(a_A\). This yields a small error on the physical normalization even if a uniform fixed-field sign cannot be certified. The correction is conservatively bounded using all signed-row variances, not a guessed signed denominator. Both independent-history quadratic Ward contractions under the absolute reference divide their Wilson-mean contractions by \(a_A^2\). The calculation is still conditional on the real frozen source links and other exterior data; it must not be applied to the unrestricted exterior covariance.

## Certified physical output

The independent degree-eight moment table recovered all seven original signed means and the coupled partition. The source coefficients of variation under the actual \(W\) are between \(0.00642\) and \(0.01172\), and the vacuum coefficient of variation is below \(0.00975\). Summing the seven exact RMS bounds gives
\[
 1.4996962510<a_A<1.4997642585
\]
(relative enclosure width below \(4.54\times10^{-5}\)), improving the earlier global-envelope-only upper bound \(52.722\). With the original orientation, the true absolute-reference two-history contractions satisfy
\[
\begin{aligned}
 -5.666066\,10^{-29}&< P/a_A^2 < -5.665551\,10^{-29},\\
 6.417912\,10^{-29}&<\widehat\delta/a_A^2<6.418496\,10^{-29}.
\end{aligned}
\]
Here \(P,\widehat\delta\) are the quadratic contractions of **separately integrated** Wilson-only signed means, not pointwise quadratic rows. The small gap between signed and RMS normalizers reflects genuinely low conditional fluctuations on this exterior; it is not hypothesized to hold on the full lattice.

Cantelli's inequality with each nonzero \(\mu_j\) gives \(W(\operatorname{sgn}(\mu_j)F_j\le0)\le (b_j-\mu_j^2)/b_j\). Summing the seven bounds gives a probability below \(6.44\times10^{-4}\) that at least one row is nonpositive in its mean orientation, under the *Wilson-only* law of this two-link fixture. This identifies a typical-region control, not an exact global sign or an estimate under a different exterior.
