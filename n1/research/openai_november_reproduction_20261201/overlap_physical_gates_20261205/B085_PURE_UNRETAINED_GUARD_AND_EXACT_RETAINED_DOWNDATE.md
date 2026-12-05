# B08.5: the original whole-cell guard admits a pure-unretained stable comparison

December 5, 2026. Consider the literal AP overlap \(D\), original terminal \(b\asymp N\), original native coarse average \(Q=Q_b\), \(QQ^\dagger=I\), \(P=Q^\dagger Q\), \(F=I-P\), and original Gaussian pivot \(A=D+\alpha P\) with \(\alpha\asymp b^{-1}\). The physical integration weight remains \(p_A=\operatorname{Pf}(CA)\) on the original same gauge histories. Write \(E\) for the genuine prior diagnostic whole-\(b\)-cell guard, with \(\eta\asymp b^{-1}\). Its already-proved mixed Poincaré estimate is \(\|u\|\le C(b\|Du\|+\|Pu\|+\|Eu\|)\). We do not assume that \(E\) covers a small fraction of a cell at physical \(b\).

## Stable comparison with no retained guard component

Replace the diagnostic contact only by \(B=FEF\) and set \(A_F=A+\eta B\), \(T_F=A_F^{-1}\). For any orthogonal \(E\),
\[
 0\preceq B\preceq I,\qquad QB=0,\qquad
 \|Eu\|\le\|Pu\|+\|EFu\|,\qquad
 \langle u,Bu\rangle=\|EFu\|^2 .
\]
Thus the identical genuine mixed Poincaré estimate gives
\[
 \|u\|\le C'(b\|Du\|+\|Pu\|+\|EFu\|).
\]
If \(f=A_Fu\), accretivity yields
\(\alpha\|Pu\|^2+\eta\|EFu\|^2\le \|f\|\|u\|\). Also \(b\|Du\|\le b\|f\|+C(\|Pu\|+\|EFu\|)\), since \(\|Bu\|\le\|EFu\|\). Combining and absorbing \(\sqrt{b\|f\|\|u\|}\) gives \(\|u\|\le Cb\|f\|\) on all the original admitted histories, with no uniform original \(A^{-1}\) hypothesis. In particular \(T_F\) exists and has the same \(c/b\) diagnostic singular gap as the old \(T=(A+\eta E)^{-1}\).

The weighted bound has the same spatial range \(b\): if \(e^{a\ell(x)}\) is a physical coordinate weight with \(\ell\) 1-Lipschitz in lattice units, \(a=c/b\), then the actual \(D\) changes by \(O(a)\) under conjugation (locality of the admitted overlap), and \(P\) changes by \(O(ab e^{C ab})\) (actual normalized cell rows, range \(O(b)\)). For site-diagonal \(E\) the same last bound applies to \(FEF\) by expanding the two \(F\)'s; multiplying by \(\alpha,\eta=O(b^{-1})\) makes both changes \(O(a)\). Take \(c\) small compared with the proven \(c'/b\) gap and use an inverse Neumann estimate. Thus localization of the original supported Ward row relative to a guard persists on scale \(b\); with the genuine whole-cell \(E\), \(B=EF\) is itself supported there. No physical \(b\)-scale distance is asserted to tend to infinity.

For the prior whole-cell guard, \([E,P]=0\), so \(B=EF\) is a projection and the removed contact is exactly \(EP=Q^\dagger E_cQ\), with \(E_c=QEQ^\dagger\) the original guard-cell projector. All these operators preserve the original chirality and charge structures, including at the AP seam.

## Exact correction when the old full guard is already computed

Let \(M_c=E_cQTQ^\dagger E_c\) on the range of \(E_c\). Testing the actual stabilized equation with its solution for any source \(Q^\dagger E_cy\) shows
\(\operatorname{Re}M_c\succeq(\alpha+\eta)M_c^\dagger M_c\), hence \(\|M_c\|\le1/(\alpha+\eta)\). Therefore \(I-\eta M_c\) is a contraction with inverse norm at most \((\alpha+\eta)/\alpha\). The retained downdate is exactly
\[
 T_F=T+\eta\,TQ^\dagger E_c(I-\eta M_c)^{-1}E_cQT.
\]
It acts at the current true gauge field. If \(r_c=\operatorname{rank}_{\mathbb C}E_c\), the positively oriented diagnostic Pfaffians obey
\[
 \big(\tfrac{\alpha}{\alpha+\eta}\big)^{r_c/2}
 \ \le\ \frac{p_F}{p_E}
 =|\det_{E_c}(I-\eta M_c)|^{1/2}
 \ \le1.
\]
Here \(p_F,p_E\) are *diagnostic* Pfaffians only, not replacements for \(p_A\). For fixed terminal side \(M=N/b\), \(r_c\le12M^4\) is cutoff-independent. The norm bound on the inverse directly gives stability also by Woodbury, and the exact Pf ratio includes the full native retained contacts.

Equivalently, for compressed contacts \(G_F=\alpha QT_FQ^\dagger\) and \(G_E=\alpha QTQ^\dagger\), at the fixed true gauge field
\[
 G_E=(I+\eta\alpha^{-1}G_FE_c)^{-1}G_F,\qquad
 G_F=G_E+\eta\alpha^{-1}G_EE_c
       (I-\eta\alpha^{-1}E_cG_EE_c)^{-1}E_cG_E .
\]
Thus the possibly order-one retained guard is explicitly undone, not approximated as small. The nonlinear map must be applied before gauge expectation and cannot be applied to an averaged coefficient. If \(E\) is a more general noncommuting site guard, the same stable gap above holds for \(FEF\); \(FEF-E\) has rank at most \(2\operatorname{rank}P\), and determinant-lemma estimates in both directions give uniformly comparable diagnostic weights at fixed \(M\), though the displayed whole-cell compression formulas need not hold. This generalization still requires the same genuine mixed Poincaré estimate for its \(E\).

## Only the true ultrasoft unretained pressure is needed for this diagnostic-to-physical remainder

For a literal original coarse row \(\nu\), define
\[
 v_F=B T_FQ^\dagger\nu,\qquad Qv_F=0,\qquad
 d_\nu^{F}=\alpha Q(A^{-1}-T_F)Q^\dagger\nu=\alpha\eta Q A^{-1}v_F .
\]
Thus no retained exit estimate or sparsity probability is needed, even when the prior guard is a union of whole cells. Testing the stabilized equation gives \(\eta\|v_F\|\le C\|\nu\|\). The earlier sharp \(QA^{-1}D\) contraction now removes all hard singular values above \(\xi=f(b)/b\), \(f(b)\to\infty\), with bound \(C\|\nu\|/(b\xi)\). The remaining right detector is precisely \(r_\xi=\mathbf1_{[0,\xi)}(|D|)v_F\), including the exact fine \(D\)-zero space. The projection can create a retained component; there is no need to assume spectral commutation with \(P\). For regular pivot fields one again has
\[
 \alpha\eta^2\operatorname{Re}\langle r_\xi,A^{-1}r_\xi\rangle
 =\|\alpha\eta QA^{-1}r_\xi\|^2+
   \alpha\eta^2\|r_\xi-\alpha P A^{-1}r_\xi\|^2 .
\]
The second term is \(O(\alpha)\|\nu\|^2\) for \(b\xi\gtrsim1\) by the exact bounded compressed contacts and the hard remainder. The primary conditional target is the true positive \(p_A\)-weighted rank-at-most-four orbit detector first derivative (normalize its rank-one vector by a fixed \(Cb^2\|\nu\|^2\) in the outer product). As before, define the insertion as zero on zero-body fields for this normalized body observable; this is not removal of arbitrary original spectator saturation. On any original positive coarse fiber, \(h_\xi^F\) is finite and \(O(b)\), and \(h_\xi^F=o(b)\) is equivalent to the exact normalized right diagnostic-to-physical remainder tending to zero when \(b\xi\to\infty\). The old full guard and its retained mean are no longer the analytic obstruction.

This does not show \(h_\xi^F=o(b)\), control the full interacting marked measure, or prove B08.5. It removes one independent retained support term in the exact same-history comparison and provides the appropriate physical-window target for the next analysis. No score change.


The pure-unretained constraint does not algebraically force \(h_\xi^F=o(b)\): the prior charge-doubled \(2\times2\) GW fixture already has \(E=F=\operatorname{diag}(0,1)\), so its original stabilized and pure-unretained comparisons coincide. Its mixing \(s=b^{-4}\) places both singulars in the actual prescribed deep band, and the exact compressed difference tends to one for \(\alpha=\eta=1/b\). This is only an algebraic warning, not a physical gauge counterexample. The new comparison therefore targets the actual deep pressure, rather than assigning a vanishing bound from block orthogonality alone.

The separate exact verifier replays 248,200 algebraic identities, including 287 singular fine-\(D\), invertible-original-pivot fixtures. The gap, charge/original normalization, and weighted locality estimates are analytic.
