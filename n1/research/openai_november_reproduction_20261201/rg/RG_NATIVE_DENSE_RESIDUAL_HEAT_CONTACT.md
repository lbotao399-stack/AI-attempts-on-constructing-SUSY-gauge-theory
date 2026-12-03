# Centered heat transport along the native staple residuals

Use the good dense near-pole fiber of [the native staple replacement](RG_NATIVE_DENSE_STAPLE_REPLACEMENT_NARROW_GAP.md). On one prescribed path or square let \(J=O(\beta)\) disjoint stiff pivots have frozen staple norms \(a_i\in[3,6]\), and put \(s_i=\beta a_i\). The retained-gap proof uses disjoint transverse boxes, their inverse-volume cost \(o(\beta^{-1})\), and an \(O(\ell)\) weak-staple union. It still applies at \(\ell=O(\beta)\); the previous assumption \(\ell\ll\beta\) was for the uncompensated transport to approach its anchor.

Factor the path exactly as \(\prod_{i=1}^J e^{X_i} H_*\), where \(H_*\) is the path with all pivots at staple centers. To obtain \(X_i\), put each pivot residual to the left of its center, accounting for reversal by inversion and conjugation, and conjugate by the frozen prefix of anchors. These transformations are orthogonal in the unit-\(S^3\) Lie algebra metric. The original path ordering is unchanged. Keep its original conditional law, including the full AP Pfaffian. Except on Haar-null antipodes, use the principal Lie algebra logarithm.

## Conditional covariances and drift

Given all other pivots the density is proportional to \(e^{s_i\cos |X_i|+V_i(X_i)}\) against Haar, with \(V_i=\log\operatorname{Pf}D\). The finite-rank derivatives and the uniform native site Green bound give uniformly bounded same-link derivatives through fixed order. In the angular integral the even base gives, with \(g_i=\nabla V_i(0)\),
\[
 E X_i=s_i^{-1}g_i+O(\beta^{-2}),\qquad
 E X_i^a X_i^b=s_i^{-1}\delta_{ab}+O(\beta^{-2}),\qquad
 E X_i^{\otimes3}=O(\beta^{-2}),\qquad E|X_i|^4=O(\beta^{-2}).
\]
For example the linear term in the density supplies the first moment and its quadratic term gives an odd integrand there; the cubic remainder is bounded by the fourth radial moment. Haar curvature and the nonquadratic radial exponent change the covariance by \(O(s_i^{-2})\), by expansion at the Gaussian scale \(s_i^{-1/2}\), with a fixed-angle exponential tail. Here \(g_i=\frac12\operatorname{Tr}(D^{-1}\nabla_i D)\) on the full original matrix with pivot \(i\) centered, including all the unfrozen future pivots at their actual values.

Let \(\mathcal F_{i-1}\) denote the raw original path prefix of pivot values. By conditioning again the predictable first moment is \(m_i=E(X_i\mid\mathcal F_{i-1})=s_i^{-1}E(g_i\mid\mathcal F_{i-1})+O(\beta^{-2})\). Set \(\widehat H_i=\widehat H_{i-1} e^{-m_i}e^{X_i}\), \(\widehat H_0=1\). Right-argument Taylor expansion of a \(C^4\) test (with invariant vector fields) gives the one-step generator \(\Delta/(2s_i)\), with conditional error bounded by \(C\beta^{-2}\|f\|_{C^4}\). Mixed translation terms involving \(m_i\) use the conditional first/second/third moments above. The central heat operators contract invariant derivative seminorms. Backward heat telescoping yields
\[
 \big| E f(\widehat H_J)-(e^{T\Delta/2}f)(1)\big|
 \le C J\beta^{-2}\|f\|_{C^4},\qquad
 T=\sum_i s_i^{-1}.
\]
The same telescope on a product group treats successive segment products jointly, with heat acting at each step in its segment coordinate. Heat reference times add under segment multiplication. One application: on this exterior \(f(g)=\chi_j(gH_*)/(2j+1)\) is an eigenfunction with eigenvalue \(-4j(j+1)\) for \(\Delta\). Multiplying \(f(\widehat H_J)\) by \(e^{2j(j+1)T}\) recovers the frozen anchor character in conditional mean up to \(C_j e^{2j(j+1)T}J\beta^{-2}\).

## Source contact in the same comparison

Let \(M\) be an actual ordered normalized Wick mark, with uniform one-coordinate \(C^3\) bounds, and \(M_i^0\) the same mark with pivot \(i\) centered. Multiplying the same angular Taylor expansion by \(M\) and conditioning first on all but \(i\), then on \(\mathcal F_{i-1}\), gives
\[
 \begin{split}
 E[M X_i\mid\mathcal F_{i-1}]
  &=s_i^{-1}E[\nabla_i M_i^0+M_i^0g_i\mid\mathcal F_{i-1}]+O(\beta^{-2}\|M\|_{C_i^3}),\\
 E[M X_i^aX_i^b\mid\mathcal F_{i-1}]
  &=s_i^{-1}\delta_{ab}E[M\mid\mathcal F_{i-1}]+O(\beta^{-2}\|M\|_{C_i^3}).
 \end{split}
\]
The signed third tensor and absolute fourth are \(O(\beta^{-2}\|M\|_{C_i^3})\), and \(E[M-M_i^0\mid\mathcal F_{i-1}]=O(\beta^{-1}\|M\|_{C_i^3})\). Consequently the backward-heat formula for \(E[M f(\widehat H_J)]-E[M](e^{T\Delta/2}f)(1)\) equals the sum of the predictable first-order contacts \(s_i^{-1}\{E[\nabla_i M_i^0\mid\mathcal F_{i-1}]+\operatorname{Cov}(M_i^0,g_i\mid\mathcal F_{i-1})\}\) paired with the right-increment gradient of the remaining-time heat test at \(\widehat H_{i-1}\), averaged over original prefixes, up to \(C J\beta^{-2}\max_i\|M\|_{C_i^3}\|f\|_{C^4}\). For fixed ordered Wick pins the direct derivative uses \(\partial G=-G(\partial D)G\) together with derivatives of pin coefficients. The second term is an actual Pfaffian response, not an independent-noise model.

This proves a same-history conditional matching channel for compensated residual transport at \(J=O(\beta)\), including the explicit mark contact. Neither the anchor curvature nor a current-relative remainder bound, full critical flow, or fixed-heavy endpoint sign follows.
