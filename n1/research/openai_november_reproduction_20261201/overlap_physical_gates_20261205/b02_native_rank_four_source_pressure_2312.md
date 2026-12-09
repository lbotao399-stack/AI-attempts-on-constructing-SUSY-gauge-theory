# Rank-four true source pressure without homogeneous UV factors

Work in the original AP real-adjoint overlap and exact gauge/collar law. Put \(A=D^*D\), \(p_0=\det(A)^{1/4}\), \(Z_0=\int p_0\,d\lambda\), with \(d\lambda\) the original gauge weight. Let \(T:\mathbb C^4\to\mathcal H\) be the four actual source legs of a specified saturated source term, with bounded operator norm and with the prescribed gauge transformation. Nothing here replaces the full signed reflection form. This is a positive diagnostic for an individual actual source span. Write
\[
 p^T_u=\det(A+uTT^*)^{1/4},\qquad u\ge0.
\]
The adjoint index is divisible by four, and the chiral nullities are even, so total complex nullity is a multiple of four. The following decomposition therefore includes every null stratum. For any bounded nonnegative actual mark \(e\), set
\[
 R_e(u)= Z_0^{-1}\int e\,[p_u^T-p_0]\,d\lambda .
\]

On invertible histories the determinant lemma gives \(p^T_u/p_0=\det_4(I+uG)^{1/4}\), \(G=T^*A^{-1}T\ge0\). The arithmetic–geometric mean inequality yields the **single moment** upper
\[
 0\le p^T_u-p_0\le (u/4)\,p_0\operatorname{Tr}_4G .
\]
Thus the physical source-span correction on the vacuum support does not require any high-moment determinant bound or an extensive homogeneous mass estimate. The function \(\det_4(I+uG)^{1/4}\) is concave: its second derivative has the sign of \((\sum_i a_i)^2-4\sum_i a_i^2\), \(a_i=g_i/(1+u g_i)\). In particular its secant excess divided by \(u\) decreases at positive \(u\).

On complex-nullity four write \(B=P_0T:\mathbb C^4\to\ker A\) in an orthonormal zero basis, with the invariant modulus of its determinant. The determinant polynomial has degree at most four in \(u\), by the rank of \(TT^*\); all coefficients up to degree three vanish on the four-dimensional kernel. Its fourth coefficient is \(\det_h(A)|\det B|^2\). This follows directly by multilinearity, taking the four null rows and columns from \(TT^*\), and holds also for singular \(B\). Thus exactly
\[
 p^T_u=u\,p_h\,|\det B|^{1/2},\qquad
 p_h=\det_h(A)^{1/4}.
\]
On higher nullity the rank-four addition cannot lift the whole kernel and \(p^T_u=0\). In particular there is no discarded source-bearing zero when using \(R_e\) to diagnose this term.

Define \(C_e=Z_0^{-1}\int_{\dim\ker A=4} e\,p_h|\det B|^{1/2}d\lambda\). This gives the two-sided separated diagnostic
\[
 C_e\le R_e(u)/u\le C_e+\tfrac14\mathbb E_0[e\operatorname{Tr}_4G],
 \qquad
 Z_0^{-1}\int_{\dim\ker A=4}e\,p_h|\det B|\,d\lambda
 \le \|T\|_{\infty}^{2} C_e .
\]
Use \(|\det B|^{1/2}\le\|T\|_\infty^2\) for the last inequality. An exact identity for the original saturated magnitude uses \(e|\det B|^{1/2}p^T_u/u\) on that sector. The same analysis holds for marked subsets and exact conditional laws with their actual nonzero normalizer.

This separates an actual source-projected inverse-square moment on the massless support from an actual deleted-quartet pressure on the saturated sector. Upper bounding the first does not upper bound the second. Nor does the rank-four positive diagnostic by itself imply a sign for any mixed source or reflection Gram entry; source phases and crossed sectors still require the genuine signed analysis. No score change.
