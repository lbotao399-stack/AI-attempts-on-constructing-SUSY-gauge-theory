# Bounded source minors under the second-block auxiliary regularization

2026-12-11 09:42 UTC. This is a fixed-gauge-history estimate for the original second-block Schur polynomial, not a new physical coarse integration or a score change.

Use the good/bad decomposition and notation \(A,H,Z_R\) of the 09:12 checkpoint. Assume the actual curvature argument gives a volume-uniform bounded inverse on the good compression and all operator norms in that Schur construction are bounded. Work in the oriented Majorana skew form: on the exceptional space let \(H_s=\mathsf C_E H\), and assume \(\mathsf C_E\) is unitary, skew, and preserves the good/bad split, as for a spin-color-independent exceptional-site projection respecting the original charge-conjugation convention. The comparison is \(H_s^+=\mathsf C_E(H+I)\), with the **same** hard-source elimination and hard coefficient.

Let \(c_1\ge\cdots\ge c_r\) be the singular values of \(C=H(H+I)^{-1}\) on the exceptional space, whose complex dimension \(r\) is even. Accretivity gives \(0\le c_j\le1\) and \(\sigma_{\min}(H+I)\ge1\). At source degree \(2k\), \(0\le 2k\le r\), the unnormalized exceptional Wick coefficient with \(2k\) column vectors \(b_1,\ldots,b_{2k}\) obeys
\[
 \big|\,[\eta_1\cdots\eta_{2k}]\,
    \int d\chi\,\exp(\tfrac12\chi^T H_s\chi+\chi^T\sum_i b_i\eta_i)\,\big|
 \ \le\
 |\operatorname{Pf}(H_s^+)|\,\|b_1\wedge\cdots\wedge b_{2k}\|\,
             \left(\prod_{j=1}^{r-2k}c_j\right)^{1/2}.
\]

**Proof.** In skew unitary congruence form, the exceptional skew matrix has two-by-two blocks of sizes \(\sigma_i\ge0\). On the exterior space of degree \(2k\), the complementary Pfaffian tensor need not have small Euclidean norm when evaluated on an arbitrary (nondecomposable) multivector. For the decomposable wedge here, change to an orthonormal frame of its span and complete the frame to a unitary basis. The coefficient is its oriented volume times the Pfaffian of the compression to the complementary \(r-2k\) coordinates. Each singular value of this compression is at most the corresponding singular value of \(H_s\); use the Pfaffian-square determinant identity there. Next \(H=C(H+I)\), so the exterior-power norm bounds the product of its largest \(r-2k\) singular values by the analogous products for \(C\) and \(H+I\). Finally divide by the full determinant of \(H+I\); the omitted \(2k\) bottom singular values are all at least one. This proof includes exact null directions and never divides by \(\operatorname{Pf}(H_s)\).

To restore the original complete source coefficient, apply the above to each term in the finite expansion with hard contact pairings and exact linearly transformed terminal columns. For bounded \(\ell^2\) terminal columns and a fixed number of external labels, the good inverse gives a uniform constant for each wedge and each hard contact. On a sector with common Pfaffian orientation, this supplies an actual normalized **auxiliary-law upper envelope** for the original unnormalized marks, uniform in exceptional rank. It is not a bound relative to the original massless normalization unless the vacuum pressure ratio is paid at the needed scale. In particular an \(o(V)\) bound on its logarithm is not an \(O(1)\) comparison for a normalized correlation. Nor does this estimate bound derivatives in the gauge variables or the residual after the next integration. Its useful feature is that one fixed source insertion removes at most its own number of small exceptional slots from the envelope, with exact saturated coefficients retained.
