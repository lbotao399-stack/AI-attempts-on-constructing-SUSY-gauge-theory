# B08.5 research: compare the same protected mismatch after direct rotation

2026-12-11 05:12 UTC. Deterministic finite-cutoff comparison for equal true nullities, preserving both actual endpoint operators and their original angles. A relative comparison criterion, not a proof that the original law meets it. No score change.

In the 04:42 notation let \(P_0,P_1\) be actual kernel projectors of equal rank, \(Q_i=I-P_i\), and \(K=(P_1-P_0)^2\). Choose a direct rotation \(U\) taking \(P_0\) to \(P_1\) on each principal-angle two-plane; take identity on common subspaces, and pair the unmatched right-angle directions orthogonally. \(K\) is a scalar on each two-plane and hence commutes with \(U\). In the common complement \(Q_0\), set
\[
 H_0=A_0|_{Q_0},\quad H_1=(U^*A_1U)|_{Q_0},\quad
 X_i=H_i^2,\quad K_0=K|_{Q_0},\quad w=\operatorname{Tr}K_0.
\]
This rotates the second protected frame for comparison, not the physical history. The absolute signed leakage in the real mass contrast is
\[
 \tfrac14\left|\operatorname{Tr}K_0[h(X_1)-h(X_0)]\right|,\qquad
 h(X)=\int_{\alpha^2}^{\gamma^2}(X+tI)^{-1}\,dt.
\]
The rotation is not arbitrary: an alignment of the kernels that does not preserve \(K\) does not give this same positive weight on both terms. The functional calculus formula is valid even for orthogonal protected directions.

For any positive \(t\), test the actual complement difference by
\[
 \eta(t)=\|(X_0+tI)^{-1/2}(X_1-X_0)(X_0+tI)^{-1/2}\|.
\]
If \(\eta(t)<1\) throughout the physical interval, the exact resolvent identities and operator order give
\[
 |\Delta F_{\mathrm{leak}}|
 \le \tfrac14\int_{\alpha^2}^{\gamma^2}\frac{\eta(t)}{1-\eta(t)}
       \operatorname{Tr}K_0(X_0+tI)^{-1}\,dt.
\]
In fact the integrand without absolute values is a single signed contraction of \(Y_t(I+Y_t)^{-1}\) against
\((X_0+tI)^{-1/2}K_0(X_0+tI)^{-1/2}\), with \(Y_t=(X_0+tI)^{-1/2}(X_1-X_0)(X_0+tI)^{-1/2}\). This avoids bounding two unrelated physical overlap inverses. \(\eta(t)\) is nonincreasing in \(t\) by contraction congruence, so a single certified value below one at \(t=\alpha^2\) suffices to use this estimate, though keeping the actual \(t\) dependence can improve it.

A stronger but regulator-independent test is \(e^{-\varepsilon}X_0\le X_1\le e^\varepsilon X_0\). Since \(h\) is operator decreasing by its resolvent integral, compare with the scalar-scaled \(X_0\) endpoints. For \(\lambda>0\) the derivative of \(h(\lambda)\) with respect to \(\log\lambda\) has absolute value at most one. Therefore
\[
 |\Delta F_{\mathrm{leak}}|\le\tfrac14 w\,\varepsilon ,
\]
uniformly as \(\alpha\downarrow0\). A sufficient true two-endpoint test is \(\|(H_1-H_0)H_0^{-1}\|\le r<1\), giving \(\varepsilon=-2\log(1-r)\) by the singular-norm sandwich on every vector. This is only on \(Q_0\), not on the full massless space. For pure protected alignment \(w=0\), the leakage is identically zero without the test.

For a measurable good subset of the original paired law, use either test there. On its complement the deterministic fallback is \(|\Delta F_{\mathrm{leak}}|\le(w/2)\log(\gamma/\alpha)\), by \(0\le h\le2\log(\gamma/\alpha)\) and the common total mass \(w\). It is the *mismatch-weighted* bad event, not just its probability, that controls this fallback. This yields a conditional avenue at mass intervals with bounded ratio; it is not a uniform massless fall-back. All of the inequalities concern the signed leakage component, not the propagating contraction or the original relative Ward pressure. Needed next: original-weight relative comparison or angle-weighted failure bound under actual accepted thermal edits.
