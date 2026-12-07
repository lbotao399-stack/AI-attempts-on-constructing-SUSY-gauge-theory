# Massless chiral-even two-source residue is supported only on nullity two

> **Untwisted physical support:** the current main [all-collar index theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/nonabelian_center_index.md) gives \(I\in4\mathbb Z\) at \(B=0\). Thus the nullity-two stratum in the criterion below is empty there, and the normalized contact-subtracted chiral-even two-source term vanishes exactly at massless finite cutoff. The criterion remains meaningful if flux or regulator is changed; it is not a claim about a tuned \(m_N\) Ward mass.

This statement concerns the original width-one adjoint overlap source at fixed finite \(N\) on the gapped Wilson-kernel collar, including overlap topological zero modes. It does not assume the one-link chart. Take the actual \(D_m=D+m(1-D)\) and \(W_m(U)=\operatorname{Pf}(C D_m)\) with the original orientation. Write \(d\mu\) for the remaining original Wilson–Haar/collar factors and assume \(Z_0=\int W_0\,d\mu\ne0\). On finite compact supports with a uniform Wilson-kernel gap, overlap entries are bounded and continuous. For \(m>0\), use the same source with the canonical contact separated:
\[
D_m^{-1}=1+(1-m)A_m,\qquad A_m=(1-D)D_m^{-1}.
\]
It is the full Pfaffian-weighted object, rather than the unweighted inverse, that admits a zero-mass limit across nullity strata.

Let \(L=D^\dagger D\). Normality, \(\gamma_5\)-Hermiticity and the native normalization \(D+D^\dagger=2L\) give
\[
(A_m)_{\rm even}:=\tfrac12(A_m+\gamma_5 A_m\gamma_5)
=\frac{m(1-L)}{L+m^2(1-L)} .
\]
Indeed \((1-D)D^\dagger+(1-D^\dagger)D=0\), \((1-D)(1-D^\dagger)=1-L\), and the denominator is \(D_m^\dagger D_m\). This also covers the \(D=1\) subspace, where \(A_m=0\).

For each fixed history with \(k=\dim_{\mathbb C}\ker D\), even by the antisymmetric Majorana representation, \(W_m=m^{k/2}w_{k/2}(U)+O(m^{k/2+1})\). This follows from \(\operatorname{Pf}^2=\det\), normality of \(D\), and the exact \(D_m=m\) on the null subspace with nonzero complementary eigenvalues at \(m=0\). On that history \((A_m)_{\rm even}=m^{-1}\Pi_0+O_U(m)\), \(\Pi_0\) the orthogonal zero-mode projector. Hence after multiplying by the true \(W_m\) the only possibly nonzero limit is the coefficient \(w_1\Pi_0\) on \(k=2\). A potential near-zero accumulation at fixed \(N\) cannot invalidate interchange of limit and gauge integral: \(W_m D_m^{-1}\) (with the fixed charge matrix on the appropriate side) is a Pfaffian cofactor matrix polynomial in the entries of \(C D_m\), uniformly bounded on the support for \(0\le m\le1\). The same holds for \(W_m A_m\) around zero by the exact contact identity. No uniform-in-\(N\) estimate on the Pfaffian integrations is asserted.

Consequently the exact weighted and normalized fixed-volume rule is
\[
\lim_{m\downarrow0}\left[Z_m^{-1}\int W_m A_m \,d\mu\right]_{\rm even}
=\frac{1}{Z_0}\int_{\{\dim_{\mathbb C}\ker D=2\}}w_1(U)\Pi_0(U)\,d\mu(U).
\]
A high-index admitted seed with \(k\ge4\) cannot by itself generate an original massless chiral-even two-source term. Such a history can still matter to four- and higher-source polynomials. If nullity two has zero gauge measure, or if the integral in the formula vanishes by another exact symmetry, the normalized two-source contact-subtracted covariance is chirally odd at fixed \(N\). One must prove that geometric/measure premise in the actual collar; evenness of \(k\) is not enough. In particular this does not promote the numerical N=12 index to a collar-wide divisibility or nullity result, and does not justify interchanging \(m\downarrow0\) with the trajectory \(N\to\infty\).

Independent audit confirmed the exact even-part formula, contact normalization, nullity order, and finite-volume cofactor domination.