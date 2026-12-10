# C15: a pole-free variational test for native shell amplification

With \(X=|H|^{-1/2}1_{(0,\eta]}(|H|) W\), keep the same \(H,W,\eta\) and the same native field. Set \(C_b=bX^*X(I+bX^*X)^{-1}\). The exact ratio is
\[
 \frac{\chi_{\lambda b}(X)}{\chi_b(X)}
 =\det_{\mathbf H}(I+(\lambda-1)C_b),\qquad \lambda\ge1.
\]
For every source vector \(e\),
\[
 \langle e,C_be\rangle=\min_v\{\|v-e\|^2+b\|Xv\|^2\}.
\]
The strictly convex quadratic minimizes at \(v=(I+bX^*X)^{-1}e\). The formula is literal in the physical source domain and works quaternionically. It also shows that a large inverse pole alone does not force a large contribution: what matters is whether there is a nearby source with that pole removed.

A sufficient pole-free trial certificate is a pair of quaternionic operators \(R,\Phi\) on the native field satisfying the **exact** equation
\[
 W(I-R)=H\Phi.
\]
No invertibility of \(H\) or change of source is required. Choosing \(v=(I-R)e\), and summing over a quaternionic orthonormal basis, yields
\[
 \operatorname{Tr}_{\mathbf H} C_b
 \le \|R\|_{\mathrm{HS},\mathbf H}^2
     +b\eta\|\Phi\|_{\mathrm{HS},\mathbf H}^2.
\]
Indeed \(X(I-R)=|H|^{-1/2}P_\eta H\Phi\) and the coefficient of \(\Phi\) has norm at most \(\sqrt\eta\). If \(R\) has a finite-rank core, split that core as in [the source-side rank lemma](c15_source_side_low_rank_shell_1442.md) or certify its source coordinates separately, rather than treating it as a large residual. Importantly, \(\chi_b\) in the base marked weight is still the *actual* unmodified first insertion; the trials estimate its strength ratio only.

For the actual link-dressed parametrix \(HA=W+E\), choose \(\Phi=A\) and \(R=-W^{-1}E\) exactly on source coordinates with strictly positive anchor; this is a conditional pole-free route if the stated weighted remainder is sufficiently Hilbert–Schmidt. Here \(W^{-1}E\) is an algebraic equality at each finite lattice, not a uniform bounded operator claim. Alternatively choose compact trial columns solving \(H\phi_x=W_x e_x\) up to a residual \(W r_x\) with small \(\ell^2\) source cost, and bound the sum of their costs. Exponential decay of bare columns is insufficient unless it beats the actual anchor decay, and a true zero vector forces \(W(I-R)\) orthogonal to it. These are required checks, not conclusions.

For the native thermal shells the exact ratio is at most \(\exp((\lambda-1)\operatorname{Tr}C_b)\); summing with the original Gaussian shell yields a sufficient exponential-square moment of the displayed certificate under the *same* \(J1_{\rm inner}\chi_b\) weight. This reduces the inverse spectral test to a source-range approximation problem where a valid certificate can be checked without evaluating any ultrasoft denominators. A typical uniform certificate and its original marked tail are not yet proved. No score credit.
