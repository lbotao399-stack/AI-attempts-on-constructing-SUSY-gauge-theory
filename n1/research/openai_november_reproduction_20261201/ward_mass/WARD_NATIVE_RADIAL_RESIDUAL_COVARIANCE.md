# Radial residual covariance at the true native absolute reference

Fix the actual exterior of one varying link. Align \(x=q_\parallel\) with the staple (at zero staple choose any axis), and angularly project the original signed raw seven-vector \(F(u)\), including vacuum if needed, at \(u=x^2\). For center-even original rows this is unchanged on the two real-coordinate signs (at nonzero staple their original weights are combined, not discarded). Let \(\rho\) be the **normalized actual Wilson-only radial law**, proportional on \(0<u<1\) to \(u^{-1/2}(1-u)^{1/2}\cosh(H\sqrt u)\,du\). Let \(A(u)=\mathbb E_{\rm angle}\sum_j\lambda_j|p_j|\) with its true original positive row weights. With \(a=\int A\,d\rho\), the original absolute-reference radial law is \(A\,d\rho/a\), and its exact once-angularly-averaged signed readout is \(R=F/A\). The angularly averaged numerator \(F\) has degree at most five when the original separated signed rows have degree at most ten. If a row is not center-even, use \(x\) and its true nonsymmetrized law instead. A positive lower envelope \(A\ge v_*>0\) can be verified by the signed vacuum angular polynomial or a genuinely positive row sum, not merely by observed nonnegative values at radial nodes.

## Exact centered identity and polynomial Gram bound

Let \(I=\int F\,d\rho\), so \(\mu=\mathbb E R=I/a\) under the actual law. Choose a radial control polynomial \(A_0\) with \(a_0=\int A_0\,d\rho>0\) and set \(c=I/a_0\), \(g=F-A_0c\), \(\Delta=A-A_0\), \(\alpha=a_0/a\). The nominal polynomial is only a control and is never used as a different sampling law. In particular \(\int g=0\), \(\mu=\alpha c\), and with \(\Sigma=\operatorname{Cov}(R)\),
\[
 a\Sigma
 =\int{}\frac{(g-\Delta c)(g-\Delta c)^T}{A}\,d\rho
   -a(\mu-c)(\mu-c)^T .
\]
This follows by expanding the second moment about \(c\), using the *actual* positive reference. If \(|\Delta(u)|\le e(u)\) and \(A\ge v_*\) on the complete chosen radial domain, put
\[
 G_*=\frac1{v_*}\int g g^T\,d\rho,\qquad
 W_*=\frac1{v_*}\int e^2\,d\rho .
\]
A nonconstant certified floor may be used instead if its divided moments are outward enclosed. For any real direction \(z\) one has the correlated bound
\[
 \sqrt{a\,z^T\Sigma z}\le \sqrt{z^T G_* z}
                       +|z^T c|\sqrt{W_*}.
\]
Specifically no denominator uncertainty needs to be paid at all along \(z^Tc=0\) beyond the certified positive floor in \(G_*\). There the exact conditional variance is \(a^{-1}\int (z^TF)^2/A\); it also has the analogous lower bound with a certified finite upper envelope for \(A\). On a shell partition, use true disjoint Wilson radial weights with per-shell lower bounds for \(A\), and sum exact polynomial Gram integrals; the global center remains the same \(c\). For degree-five \(F,A_0\), \(G_*\) requires at most degree-ten radial moments of the genuine tilted law. A two-point slice comparison does not establish \(e(u)\) or the needed global floor. If a true measurement already validates bounds for \(\int \Delta^2/A\), use them directly rather than incurring the floor in \(W_*\).

## Relation to the original independent-history Ward target

Let \(B=B^T\) be the actual oriented reader and \(\theta=\mu^TB\mu\). Independently projected histories still estimate \(\theta\), not the same-history diagonal. Write \(L=\mu^TB\Sigma B\mu\) for the original linear-influence term in the pair variance. Since \((B\mu)^T c=\theta/\alpha\), the part due to denominator deviations contributes at the *signed determinant scale*, not the component-current scale:
\[
 \frac{\sqrt{L}}{|\theta|}
 \le\frac{1}{\alpha\sqrt a}
 \left(\frac{\sqrt{c^T B G_* Bc}}{|c^TBc|}+\sqrt{W_*}\right)
 \quad(\theta\ne0).
\]
The signed polynomial Gram term can still be large relative to a small physical determinant; it must be measured, not assumed small. The quadratic pair-variance term remains separate. In the exactly collinear case \(F=A_0c\) the entire radial covariance is confined to \(c\), and the first-influence relative error has only the single scalar ratio fluctuation. None of this moves the true exterior marginal: after this conditional audit it is still weighted by its true integrated reference mass (including \(a\) and the original Wilson conditional normalizer), not by \(a_0\). Exterior contributions for the full weak-coupling proof still require an original law, and a zero or sign-changing vacuum floor needs a different lower bound or true weighted audit. There is no ambient endpoint or scoring claim.
