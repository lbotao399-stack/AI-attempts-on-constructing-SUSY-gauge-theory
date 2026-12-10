# B08.5: original polynomial-floor conditioning on one genuine link patch

Let \(\nu(dU_S\mid U_{S^c})\) be the actual Wilson/collar conditional law on a finite set \(S\) of \(k\) original links (not independent Haar after conditioning). Let \(q_*\) tilt it by \(p_*=\det(A^2+u^2)^{1/4}\) with polynomial \(u>0\); powers may be changed by fixed normalization constants. Both endpoints below are admitted on the same strict Wilson collar and have identical outside links. Uniform gapped Wilson-sign locality implies
\[
 \|A(U')-A(U)\|_1\le C\sum_{\ell\in S}d(U'_\ell,U_\ell).
\]
Indeed the finite Wilson difference has that nuclear-norm bound, each link affects only finitely many components, and use the resolvent identity inside the sign contour with fixed gap, integrating the product of bounded resolvent norms. No intermediate on a possibly inadmissible gauge-field path is required. The straight interpolation of the two **Hermitian matrices** gives \(|\log p_*(U')-\log p_*(U)|\le C u^{-1}\|A(U')-A(U)\|_1\) since the scalar derivative is bounded by \(C/u\). Therefore on any positive-measure true conditional subdomain \(\Omega\) of link diameter \(\delta\), every event \(\mathcal A\subset\Omega\) obeys
\[
 e^{-C k\delta/u}\nu(\mathcal A\mid U_{S^c},\Omega)
 \le q_*(\mathcal A\mid U_{S^c},\Omega)
 \le e^{C k\delta/u}\nu(\mathcal A\mid U_{S^c},\Omega).
\]
For a thermal width \(\delta=O(\beta^{-1/2})\) and \(u=\beta^{-b}\), the variation cost is small for actual patch size \(k=o(\beta^{1/2-b})\), when \(b<1/2\). This is a local conditional comparison rather than an \(e^{O(V)}\) exterior penalty. It says nothing about whether \(\Omega\) itself is frequent.

There is an alternative sharper condition. Let \(B\) be the multiplication by the square root of a fixed sum of exponential link-support anchor weights on \(S\), clipped or rescaled so \(\|B\|\le C\) and \(\|B\|_{\mathrm{HS}}^2\le C k\). The physical sign difference has the exact form \(E=B Z B\), with \(\|Z\|\le C\delta\), from the two gapped Wilson endpoint resolvents. For example, divide the exponentially localized endpoint kernel of each varied link by one half weight at each endpoint, then use Cauchy–Schwarz on the sum of links and bounded lattice incidence for the weighted Schur rows/columns. For a genuine fixed conditional anchor \(U_0\), use the original \(\mathcal R=B(A(U_0)+iu)^{-1}B\). The exact finite determinant ratio is
\[
 \frac{p_*(U)}{p_*(U_0)}
 =|\det(I+\mathcal R Z)|^{1/2}.
\]
If \(\delta\|\mathcal R\|\le c\) with sufficiently small fixed \(c\), the convergent log gives
\[
 |\log p_*(U)-\log p_*(U_0)|
 \le C\delta\|\mathcal R\|_1
 \le C\delta k/u .
\]
The first bound follows directly from \(|\operatorname{Tr} X^n|\le\|X\|_1\|X\|^{n-1}\) and is useful when the true local compression is much better than the global \(u^{-1}\) bound. With a verified local trace/norm supplier, the cost for \(\Omega\) is governed by this actual same-history Green compression, not a bare energy shell. Neither a suitably extensive patch cover nor a normalized comparison to the zero-mass/original heatbath law follows. No gate passed.
