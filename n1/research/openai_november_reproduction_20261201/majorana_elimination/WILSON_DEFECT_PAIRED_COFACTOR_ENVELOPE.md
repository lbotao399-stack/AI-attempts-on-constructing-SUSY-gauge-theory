# Paired defect-Schur bound for complete Majorana cofactors, including zeros

The [squared-operator defect split](WILSON_BAD_SITE_SQUARED_SCHUR_AND_DIRICHLET_EDGE.md) gives a uniformly positive principal block \(A\) of \(K=D^\dagger D\) on good sites, and \(S=C-B^\dagger A^{-1}B\) on the retained defect sites. Here is a pointwise bound on actual **ordered unnormalized** Majorana cofactor insertions in terms of the defect spectrum. It avoids replacing the marked numerator by a Pfaffian times divergent scalar inverse norms through a zero.

Work in the real adjoint-link basis (AP signs real). For an explicit Euclidean gamma basis take \(\gamma_0=\sigma_1\otimes I\), \(\gamma_1=\sigma_2\otimes\sigma_1\), \(\gamma_2=\sigma_2\otimes\sigma_2\), \(\gamma_3=\sigma_2\otimes\sigma_3\). The spin antiunitary \(J=\gamma_1\gamma_3\,\mathrm{conj}\) commutes with every \(\gamma_\mu\) and has \(J^2=-1\): the two imaginary gammas anticommute with the real product, the real gammas commute, and the product squares to \(-I\). Therefore \(D,K\) commute with \(J\); site projections preserve it, and \(A,S\) inherit it. All eigenvalues of each Hermitian block have even multiplicity. Denote by \(\mu_1\le\cdots\le\mu_r\) the square roots of the eigenvalues of \(S\), counted once per pair. Suppose \(A\succeq a_0 I\) and put \(\mu_j=\infty\) for \(j>r\) only in the denominator below. With \(T=\begin{pmatrix}I&A^{-1}B\\0&I\end{pmatrix}\),
\[
 K=T^\dagger\,\operatorname{diag}(A,S)\,T,\qquad
 |\operatorname{Pf}(\mathcal C D)|=(\det A)^{1/4}\prod_{j=1}^{r}\mu_j .
\]
The triangular identity retains the boundary coupling \(B\); it is not a replacement by the raw diagonal defect.

Let \(Q_p\) be an ordered \(2p\)-pin Berezin coefficient for orthonormal pin columns at the total fermion level, and \(\sigma_1\le\sigma_2\le\cdots\) the singular values of \(D\) counted once per pair. In a unitary spin-and-site basis containing the pin columns, \(Q_p\) is the complementary Pfaffian up to a unit-modulus factor. The singular values of that square compression are bounded above by the largest singular values of \(\mathcal C D\) via the min-max principle. Therefore \(|Q_p|\le|\operatorname{Pf}(\mathcal C D)|/\prod_{j=1}^p\sigma_j\) off zeros; arbitrary fixed source columns multiply the bound by their exterior volume (or product of norms). This is a statement for the antisymmetrized ordered cofactor, not the product of separately estimated Green entries.

Min-max applied to the congruence gives \(\sigma_j\ge\|T^{-1}\|^{-1}\min(\sqrt{a_0},\mu_j)\). Combining only on the **removed** pairs yields
\[
 \frac{|Q_p|}{(\det A)^{1/4}}
 \le \|T^{-1}\|^p
       \frac{\prod_{j=1}^{r}\mu_j}
            {\prod_{j=1}^{p}\min(\sqrt{a_0},\mu_j)} .
\]
The right side extends continuously at zeros: replace each \(j\le\min(p,r)\) ratio by \(\max(1,\mu_j/\sqrt{a_0})\), keep \(\prod_{j>p}\mu_j\), and if \(p>r\) include \(a_0^{-(p-r)/2}\). This gives a finite bound through the first \(p\) soft defect pairs and a remaining small factor if more than \(p\) pairs are soft. Basis compression and continuity give the bound also at an exact zero. There is no volume-sized power of \(\|T^{-1}\|\); the factor depends on the pin order, while \((\det A)^{1/4}\) preserves the true bulk magnitude.

For a sum of physical gauge-invariant current monomials this applies to each raw coefficient with its exact spin/color amplitudes and AP seam. It provides an envelope for integrating full signed cofactors without new small-inverse errors. It does **not** determine the Pfaffian orientation, the signed normalization, or the cancellation scale of the complete reflected current. Those still need to be compared in the actual ensemble, not just bounded by sums of absolute envelopes.
