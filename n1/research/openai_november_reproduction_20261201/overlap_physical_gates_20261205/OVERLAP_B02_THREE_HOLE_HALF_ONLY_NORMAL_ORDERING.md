# Ambient B02: exact three-hole defect after half-only normal ordering

Work at finite cutoff with the original adjoint AP overlap Majorana skew \(A(U)\) in the exponential \(\exp(\psi^T A\psi/2)\). The coefficients below are raw Berezin numerators with the actual gauge measure and both time cuts; the original physical \(Z\) is only the common positive normalizer. Retain the native graded reflection (including its spin phase and reversal) in the test variables. These formulas also hold at zeros of the physical Pfaffian.

Let \(O_{v_1,\ldots,v_k}\) be the complementary Grassmann hole in the appropriate half, characterized by
\[
 [\Omega]\,O_{v_1,\ldots,v_k}\,\ell_1\cdots\ell_k
   =\det(v_i^T\ell_j).
\]
The half volume is the fixed canonical ordered volume. Here \(v_i\) are allowed gauge-covariant half-supported spin-color columns (viewed in coefficient coordinates), as in the prior saturated one-hole test. When multiplying by a separate half gauge bump keep that factor in the raw integrand.

Choose an antisymmetric **half-only**, charge-compatible, gauge-covariant two-form \(R_+(U_+)\). The reflected half uses precisely its reflected form \(R_-\), i.e. reflection intertwines the corresponding even Grassmann exponential. Test the genuine admissible observable
\[
 \widetilde O_{v_1,\ldots,v_k}
    = e^{-\psi_+^T R_+(U_+)\psi_+/2}\,O_{v_1,\ldots,v_k}.
\]
For \(k=1\) this changes nothing; for \(k=3\) the sum has only its original \((d-3)\)-fermion term and the quadratic correction in degree \(d-1\). The exponential is even, so no reordering sign appears when it is moved past the other even quadratic elements. The raw reflected one-/three-hole matrix is consequently computed with **unchanged cross block** \(B=A_{-+}\) but diagonal blocks \(D_\pm=A_{\pm\pm}-R_\pm\); this is an identity for these inserted observables, not a modification of the gauge action or partition. A choice \(R_\pm=A_{\pm\pm}\) evaluated using the full four-dimensional gauge history is in general *not* a permitted half observable.

## Exact three-hole and mixed entries before gauge integration

Compress to the three marked directions in each half by multilinearity. Denote the resulting skew diagonal forms by \(D_-,D_+\), the \(3\times3\) cross form by \(B\), and set
\(a=(D_{-,23},-D_{-,13},D_{-,12})^T\),
\(b=(D_{+,23},-D_{+,13},D_{+,12})^T\)
with one-based indices. The ordered three/three numerator is
\[
 \det B-a^T B b .
\]
In particular the sole residual is bilinear in the **two** same-side reference errors. To check the signs: moving the completed minus tuple past the odd plus hole contributes minus; the pure-cross Pf of six variables is \(-\det B\). When one cross entry \(B_{ij}\) is used, removing both \(i,j\) gives the product of the two internal skew pairs with the alternating coordinates above and the opposite contribution. For one negative hole and three positive holes the corresponding answer is \(-B b\) (a scalar row contraction), for three against one it is \(-a^T B\), and for one against one it is \(-B\) with local one-hole conventions. Reflection phases reside in the reflected directions chosen in the first half: these unreflected algebra signs are not a choice of a post hoc physical positive convention.

Consequently
\[
 |\mathcal M_{33}-\mathcal M_{33}^{\mathrm{det}}|
 \le \int dW_\beta\,
         |f_-(U_-)\,f_+(U_+)|\,
         \|a(U)\|\,\|B(U)\|_{\rm op}\,\|b(U)\| .
\]
In this estimate a documented stronger bound may be inserted for the exact original cross matrix on each history. If \(a,b\) are square integrable and \(B\) bounded, Cauchy–Schwarz gives an ambient bound by the product of the two same-side RMS errors times the true cross bound and sup norm of the bumps. If one residual block is identically zero on the tested support, the three/three residual vanishes but a one/three mixed entry can still survive. Therefore even positivity of the pure determinant comparison is not sufficient for the full graded kernel. A strict negative quadratic form of the ambient determinant comparison larger than its residual bound **is** a physical obstruction on that finite probe set, after the prescribed reflection has been applied.

## An actual half-only reference and a distinct locality estimate

For a fixed Wilson gauge law (or its actual product plaquette collar), normalize the **pure gauge law after saturation**, not a Pfaffian-reweighted proxy, and set \(R_+(U_+)=\mathbb E[A_{++}\mid U_+]\). For this **algebraic choice** permit any antisymmetric gauge-covariant coefficient two-form; no free overlap operator, GW relation or invertibility is required of \(R_+\). Compact-group conditional disintegration and covariance yield a covariant version by averaging, and reflection supplies \(R_-\). For fixed half-local marked columns this reference minimizes the conditional squared pair errors, and the exact conditional variance identity permits comparison to two independent completions of the *same* half. This is not a claim that such conditional means are efficiently computable.

On an actual gapped plaquette-collar law, for marks at depth at least \(\ell\), compare two admitted completions that agree on their half, using only the two endpoint donor gaps, not a path through the collar. The exact gapped sign-resolvent identity contains the Wilson-kernel difference supported beyond the common half or on its cut links. Each exponentially decaying donor resolvent must propagate from an interior marked site to that difference. Standard lattice exponential summation absorbs polynomial lattice-volume factors into a weaker exponent and yields \(C e^{-2c'\ell}\) for each local diagonal-block matrix-entry error with bounded fixed-support spin rows. It yields the same order for the above conditional reference. This remains a bound on the specific collar law, not the unrestricted physical law; if the determinant of \(B\) is itself very small one must compare the actual relative scales. No finite ambient sign or score change follows from this reduction alone.

The included exact checker uses canonical Grassmann multiplication independently of Pfaffian formulas and tests one/three sectors, real skew reference counterterms, and zero Pfaffian cases.
