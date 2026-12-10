# C15: a finite-rank resonance needs a first-cofactor estimate, not an inverse moment

Use the literal C15 positive insertion
\[
 B_\eta=W1_{(0,\eta]}(|H|)|H|^{-1}W,\quad
 \chi_\ell=\det_{\mathbf H}(I+\ell B_\eta),\qquad \ell\ge0 .
\]
Symplectic determinants count one eigenvalue per quaternionic dimension. Work on the original positive-Pf support, with the original clock weights unchanged. Let \(P\) be an actual isolated spectral cluster of \(|H|\), of quaternionic rank \(r\), with positive eigenvalues \(s_1,\ldots,s_r\); protected or null fields are not assigned inverse values. Write the magnitude of the massless Pfaffian as \(p_h\prod_j s_j\). Define \(B_h=W(1-P)1_{(0,\eta]}(|H|)|H|^{-1}W\) and \(w_P=\|PW^2P\|\). Then the exact pointwise bound is
\[
 p\,\chi_\ell\ \le\
 p_h\det_{\mathbf H}(I+\ell B_h)\prod_{j=1}^r(s_j+\ell w_P).
\]
For positive \(X,Y\), \(\det(I+X+Y)\le\det(I+X)\det(I+Y)\): in complex representation factor \(I+X\), switch the nonzero spectrum of the resulting \(Y\) sandwich, and apply \(Y^{1/2}(I+X)^{-1}Y^{1/2}\preceq Y\). Taking positive square roots gives the quaternionic form. In the cluster factor, first enlarge the selected subprojection to all of \(P\) in Loewner order. Sylvester's determinant identity changes the cluster inverse determinant into \(\det_{\mathbf H}(S+\ell PW^2P)/\det_{\mathbf H}S\), \(S=|H||_P\), so the physical Pfaffian cancels the denominator. This also explains why splitting the resonant eigenvalues causes no singular inverse power in this first-cofactor bound. It does not assume independence between \(B_\eta\) and the source.

Here is a fixed-cutoff stability consequence at a genuine isolated AP toron-type fiber. State the inputs explicitly: eight complex (four quaternionic) low singulars are bounded by \(K_N |t-g(z)|\) with radial fiber coordinate \(t\), transverse coordinates \(z\), and the remaining singular values bounded below by \(g_N>0\). Assume the actual exterior variation perturbs \(H\) by at most \(\epsilon<g_N/4\) uniformly on this patch. Weyl's singular-value inequality gives four split quaternionic singulars bounded by \(K_N|t-g(z)|+\epsilon\), with the hard lower bound still \(3g_N/4\). For bounded true Haar and ordinary terminal-weight densities, the positive first-cofactor mass on \(|t-g(z)|\le d\) satisfies an upper bound by a constant times
\[
 |\mathcal Z|\, d\,
 \sup_{\rm patch}\!\left[p_h\det_{\mathbf H}(I+\ell B_h)\right]
 \left(K_N d+\epsilon+\ell\,\sup_{\rm patch} w_P\right)^4 .
\]
Here \(|\mathcal Z|\) is the transverse chart volume and all constants in the local density bound can depend on the cutoff and chart. It is the actual conditional measure, or its unnormalized numerator if the true conditional denominator has not been bounded. If the flat cluster has \(w_P=O(1/V)\), continuity gives that size on a sufficiently small fixed-cutoff neighborhood; it does not establish its radius uniformly in \(N\). The pointwise inequality is taken on positive support; the upper bound survives taking limits from that support without defining an inverse on exact nulls.

An alternative shell statement is \(\chi_{\lambda b}(B_\eta)\le \lambda^r \det_{\mathbf H}(I+\lambda b B_h)/\det_{\mathbf H}(I+b B_h)\cdot \chi_b(B_\eta)\) for \(\lambda\ge1\). It follows by the determinant lemma for the same \(r\)-column positive factor over the hard part. Indeed \(\lambda (I+\lambda bB_h)^{-1}\preceq\lambda(I+bB_h)^{-1}\); comparison of the \(r\)-dimensional factors bounds their ratio by \(\lambda^r\). Thus a finite resonant cluster exacts a polynomial thermal-shell cost even when its inverse moments diverge. The hard factor and genuine native one-scale marked normalization are still needed. No ambient prevalence, heatbath estimate, or score change.
