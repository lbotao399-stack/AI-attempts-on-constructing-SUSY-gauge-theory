# Same-branch Ward secants from two native Gram readings

Use [the physical signed branch decomposition](WARD_HEAVY_SECANT_BRANCH_SUPPLIER.md). For either fixed energy branch, write \(a=A|\sinh E|\), \(Z_\pm=\int ae^{\pm hE}\), \(Z_0=\int a\), and let \(p_\pm\) be the corresponding normalized positive tilted laws. An empty branch has zero contribution. Put \(m_\pm=\int d\,dp_\pm\), \(v=\operatorname{Var}_{(p_++p_-)/2}(d)\), where \(d\) is the real electric fraction of the complete native mark. The signed same-branch secant is exactly
\[
I_{\sigma\sigma}=\int_{\sigma E,\sigma F>0,\ E>F}a(E)a(F)\sinh[h(E-F)](d(E)-d(F))
=\tfrac12 Z_+ Z_-(m_+-m_-).
\]
To prove it, extend to all ordered pairs with factor \(1/2\) and expand the odd sinh factor. This uses the signed increments directly; a pointwise positive-part bound is stronger than needed for controlling the net numerator.

The Hellinger affinity of the two normalized tilts is \(H=Z_0/\sqrt{Z_+Z_-}\). Cauchy in their sum gives \(|m_+-m_-|^2\le2v\int(p_+-p_-)^2/(p_++p_-)\). Cauchy once more gives \(\int p_+p_-/(p_++p_-)\ge H^2/2\), so
\[
|I_{\sigma\sigma}|\le\sqrt{Z_+Z_-(Z_+Z_--Z_0^2)}\sqrt v.
\]
In these formulas use densities with respect to any common dominating measure. The coefficient is sharp from the affinity and the variance alone, for symmetric opposite exponential tilts on two equally weighted energies with a nonconstant \(d\): the two density ratios are reciprocal and equality holds in both Cauchy steps. If individual signed means are known accurately, the exact difference can be used instead.

Let \(u_E,e_E\) be the original full and electric Gram columns, \(A=\|u_E\|^2\). Then \(A(d-d_0)^2\le\|e_E-d_0u_E\|^2\) for any real constant \(d_0\). The resulting sum of the two positive native \(|\sinh E|e^{\pm hE}/(2Z_\pm)\)-weighted branch Grams gives an upper bound on \(v\). The coefficient of \(d_0^2\) in that mixed Gram is one, so the minimizing constant is the mixed mean \((m_++m_-)/2\) if known; alternatively use a fixed feasible shift to maintain a rigorous upper bound. This uses the original centered time orientations and all complete source contacts, with no new longer lag and no pointwise lower bound on \(A\).

To certify the heavy sign, compare the signed opposite-branch determinant of the original moments against the sum of these two upper bounds. The identities and inequalities were independently replayed on 520 exact rational finite measures. No actual heavy-mass branch moments or unrestricted Ward sign are claimed.
