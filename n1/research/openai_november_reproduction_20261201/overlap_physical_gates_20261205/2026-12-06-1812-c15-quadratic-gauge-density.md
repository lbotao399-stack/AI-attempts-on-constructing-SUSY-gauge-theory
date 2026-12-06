# C15: quadratic curvature criterion for actual full-mixed gauge fluctuations

Use the same full mixed-Weyl ternary dictionary, original positive massless terminal scalar tilt, and one common fixed block translation convention. Write \(A=D+\tau P\), \(B=\gamma_5A\), \(a=\tau(1+\tau)\), and \(P_i\) for the full retained cell. Its conditional signed chiral occupancy mean is \(m_i=a\operatorname{Tr}_Q(P_iB^{-1}P_i)\) on positive terminal support. Let \(Q_{\rm bad}\) be the site projection of the bad cells from the strict local curvature capture, \(B_*=\gamma_5(A+\tau Q_{\rm bad})\), and \(m_i^*=a\operatorname{Tr}_Q(P_iB_*^{-1}P_i)\). This repairs only comparison operators; the actual gauge law is unchanged. Both \(B_*\) and the free mixed terminal \(B_0\) have a uniform gap and exponentially local inverses.

## Pointwise quadratic comparison

There are uniform constants \(c,C>0\), on the canonical AP isotropic torus, such that
\[
|m_i^*|\le C\left(\sum_p e^{-c d(p,i)}e_p+e^{-cN}\right),
\qquad e_p=1-\tfrac12\Re\operatorname{Tr}U_p .
\]
Unlike a generic first-order comparison, the first variation of the color-traced diagonal vanishes in every physical link direction separately; no reflection symmetry of the particular history is needed.

Here is a same-history endpoint proof. In a nonwrapping coordinate tree chart of radius \(c_1N\) about \(i\), after moving the scalar AP seam away, let \(L_e\) be the adjoint link matrix. The differences of neighboring coordinate paths fill with at most \(C(1+d(e,i))\) plaquettes, all within \(C(1+d(e,i))\) of \(i\). Unitarity and Cauchy–Schwarz show \(\delta_e^2=\|L_e-I\|^2\le C(1+d(e,i))\sum_{p\ {\rm in\,fill}} e_p\), since \(\|\operatorname{Ad}U_p-I\|^2\le 8e_p\). Outside the chart use \(\delta_e\le2\). For any fixed sufficiently small \(u>0\) this implies
\[
\sum_e e^{-u d(e,i)}\delta_e^2 \le C_u \sum_p e^{-c_u d(p,i)}e_p+C_u e^{-c_uN}
\]
by distance comparison and the polynomial growth of the four-dimensional lattice. The diagonal support error \(q_x=1_{\{x\text{ bad cell}\}}\) obeys the same weighted bound by the fixed positive plaquette threshold and fixed-size cell fillings.

Expand every adjoint link as \(L_e=I+\ell_e+r_e\), \(\ell_e=(L_e-L_e^T)/2\in\mathfrak{so}(3)\), \(r_e=-\frac12(L_e-I)^T(L_e-I)\), so \(\|r_e\|\le \delta_e^2/2\). The backward link has the corresponding transpose. The finite-range Wilson kernel \(G\) therefore splits \(G-G_0=G_1+G_2\), where \(G_1\) has one traceless \(\ell_e\) color insertion and \(G_2\) has the local quadratic bound. The projection \(P\) and each \(P_i\) are finite local products of transported frames and their transposes. Expand these finite path products at identity by telescoping: their linear part likewise has one \(\ell_e\), and the remainder per entry is bounded by a constant times the sum of \(\delta_e^2\) in its fixed cell path neighborhood. This does not require small links globally; a product with at least two perturbations is bounded by a sum of their squares since all factors are uniformly bounded.

For the literal Wilson sign, use the exact identity
\[
R-R_0=-R_0(G-G_0)R_0+R_0(G-G_0)R_0(G-G_0)R,\qquad R=(G-it)^{-1}.
\]
The first-order term uses \(G_1\) only. Both endpoint Wilson kernels are gapped, hence both resolvents admit spatial exponential kernels bounded by \(C e^{-u d}/\sqrt{g_0^2+t^2}\) at a uniform \(u>0\). The differentiated sign term and quadratic remainder are integrable in \(t\), with two and three resolvents respectively. Consequently the sign remainder has local weighted kernel bounds by the curvature square expression above. Use the same exact second-order resolvent identity for \(B_*^{-1}\) versus \(B_0^{-1}\), whose endpoint gaps are uniform, putting the term \(\tau\gamma_5Q_{\rm bad}\) in the bounded remainder. To make the estimate directly in the anchored trace, expand \(P_i B_*^{-1}\) with \(P_i^0, P_i^{(1)}\) and its finite-path remainder. Each term except the constant and the two linear terms has either one localized squared-link remainder, a bad-cell insertion, or at least two first-order link insertions. In a chain of exponentially localized kernels anchored at the same cell, the path length dominates \(d(e,i)+d(e',i)\) up to a fixed factor. Bound \(\delta_e\delta_{e'}\le(\delta_e^2+\delta_{e'}^2)/2\) and sum remaining exponential convolutions at a smaller exponent. The Wilson sign remainder can be inserted before performing the convergent resolvent integration. These path estimates produce the displayed quadratic bound, without assuming gaps at any interpolation.

In the constant term the free diagonal trace vanishes by the physical spatial reflection about the cell center, which preserves the complete dictionary and flips \(\gamma_5\) (AP is in time). In each linear term all other color factors are identities, so its complete color trace vanishes by \(\operatorname{Tr}\ell_e=0\). This includes the derivative of the dictionary frame, not just the derivative of the Wilson operator. The trace conclusion also holds when the tree change of gauge is independently chosen for each history and anchor, since the actual trace is gauge invariant.

## Consequence and remaining input

Let \(\Lambda_i=\sum_p e^{-c d(p,i)}e_p\), \(\mathcal M_2=\sup_i\mathbb E\Lambda_i^2\), and \(\mathcal D_\beta=\mathbb E[\operatorname{rank}Q_{\rm bad}/V]\), all in the actual full-mixed terminal law. The previous fixed-terminal compressed inverse difference has bounded norm and rank at most \(\operatorname{rank}Q_{\rm bad}\), so block translation covariance gives \(\mathbb E|m_i-m_i^*|^2\le C\mathcal D_\beta\). Thus for any deterministic real \(f\),
\[
\operatorname{Var}_U(\mathbb E[X_f\mid U])
 \le C(\mathcal M_2+\mathcal D_\beta+e^{-cN})\left(\sum_i|f_i|\right)^2 .
\]
In particular, \(\sup_p\mathbb E e_p^2\le C\varepsilon_\beta^2\) in the true law would give both \(\mathcal M_2=O(\varepsilon_\beta^2)\) by weighted CS and \(\mathcal D_\beta=O(\varepsilon_\beta^2)\) by the fixed bad threshold. The subvolume condition for bounded profiles would improve from \(R^4\varepsilon_\beta\to0\) to \(R^4\varepsilon_\beta^2\to0\), when \(\varepsilon_\beta=\log(2+\beta)/\beta\), in combination with the already proved intrinsic estimate. Even without the second moment, this proves a pointwise curvature-linear repaired density and a local absolute first-moment bound \(O(\varepsilon_\beta)\). Existing first-moment entropy does not imply the needed fourth-link/second-plaquette moment, because finitely sized bad defects can occur at density \(O(\varepsilon_\beta)\). This is not an unconditional improvement of the physical variance, a statement about sparse dictionaries, or a score claim.


## Exact zero momentum and a Fourier criterion

The fixed-history massless activity has chiral charge selection: every nonzero normalized particle pattern has occupied plus minus occupied minus equal to \((h_+-h_-)/2=\operatorname{ind}D/2\), by saturation of whole charge pairs and chirality balance of the massless Cayley remainder. Equivalently the particle-hole projection has deterministic total number. Thus \(\sum_i m_i=\operatorname{ind}D/2\) on positive-terminal support and intrinsic variance of the constant test is zero. With \(M\) the number of coarse cells (not fine volume), the real translation-stationary covariance \(C(z)=\operatorname{Cov}(m_0,m_z)\) has structure factor \(S(p)=\sum_z e^{-ipz}C(z)\) and
\[
S(0)=\operatorname{Var}(\operatorname{ind}D)/(4M).
\]
An exact Dirichlet-only bound is impossible even on the law conditioned that every cell is good. Indeed the prior native all-spatial-identity interface clutching defect of index \(\pm4\) can be chosen on a sufficiently fine fixed base so all its adjoint plaquette defects are below the stricter good-cell threshold; embedding it into large tori keeps this property. For the full mixed dictionary all-good implies positive gapped terminal vacuum weight. The defect neighborhood and the vacuum neighborhood are both open and have distinct index and positive conditional weight. This shows strictly nonzero constant-test variance for each such finite geometry; it supplies no quantitative lower bound on susceptibility as \(N,\beta\) grow.

A precise remaining Fourier criterion is therefore to isolate the true susceptibility rather than assume a vanishing constant mode. By symmetry of \(C(z)\) and \(|1-\cos(pz)|\le \frac12 |p|^2 d(z,0)^2\),
\[
S(p)\le \frac{\operatorname{Var}(\operatorname{ind}D)}{4M}+
 C|p|^2 \sum_z d(z,0)^2|C(z)| .
\]
Use shortest torus representatives; the Fourier phase is unchanged, and discrete \(|p|^2\) compares uniformly to the nearest-cell kinetic symbol on the Brillouin zone. Parseval gives a gauge variance bound by the susceptibility times \(\sum f_i^2\), plus the indicated covariance moment times \(\sum_{\rm edges}|\nabla f|^2\), improving on the all-pairs bound when those quantities are controlled. In any fixed-index positive terminal ensemble the susceptibility term is exactly zero. No summable connected covariance moment for the original full mixed law is established here; neither the local quadratic comparison nor absence of bad cells alone implies it.
