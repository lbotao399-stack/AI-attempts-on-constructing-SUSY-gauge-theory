# Native AP overlap: complex-resolvent pressure comparison (00:12 UTC)

This supplements the tunable-floor same-source note at 23:42. It improves the fieldwise pressure upper without changing the overlap sign, gauge collar, source law, or massless partition. No physical endpoint, graded RP, or assessment credit follows.

Let \(A=\Gamma_5D\) be the literal AP Hermitian adjoint overlap on the admitted collar, and \(A_F\) its free AP comparison. Put \(p_\lambda=\det_{\mathbb H}(A^2+\lambda)^{1/2}\). The established collar's uniform Wilson-kernel gap implies uniform exponential row and column sums for \(A\). Everything below only uses resolvents at a nonzero distance from the real axis, including for fields on which \(A\) has a kernel.

## Fieldwise estimate

Write \(s=\sqrt{\lambda}\in(0,1]\) and fix a site \(x\). Put the admitted field in the local lexicographic gauge on a box of radius \(4R\) about \(x\), with the same AP seam convention for \(A_F\). Let \(\delta_x\) be the largest link deviation on that box and let \(P\) project on the box of radius \(2R\). The Wilson-sign contour resolvent identity gives
\[
 \|P(A-A_F)P\|\le C(\delta_x+e^{-cR}).
\]
Indeed, the link perturbation supported strictly inside the larger box has finite stencil and norm \(O(\delta_x)\); the remainder connects to \(P\) only across a buffer via the uniformly exponentially local Wilson resolvents. Use the actual and free gapped contours on the same common set enclosing their positive/negative spectra. Outside the box the gauge can be extended arbitrarily as a site transformation. No global weak gauge is needed.

For either \(A\) or \(A_F\), denote the resolvent of \(t+iA\) by \(R_t\) (\(t\ge s\)). Conjugating \(A\) by the diagonal weight \(\exp(\gamma d(\cdot,x))\) costs \(C\gamma\) in norm by the exponential Schur bound, uniformly in the torus. Taking \(\gamma=c\min(t,1)\) and using a Neumann series gives \(\|R_t|x\rangle\|\le 1/t\) and either oriented \(x\)-to-outside-box block norm at most \(C t^{-1}e^{-c R\min(t,1)}\). The reversed orientation follows from the adjoint resolvent. Constants absorb the fixed spin–color multiplicity. Apply the resolvent identity, split the perturbation into \(P(A-A_F)P\) and terms with one factor \(1-P\), and use \(\|A-A_F\|\le C\) globally. Then
\[
 \|[R_t-R_{F,t}]_{xx}\|
 \le C t^{-2}[\delta_x+e^{-cR}+e^{-cR\min(t,1)}].
\]
Using \(\log(A^2+s^2)=2\,\mathrm{Re}\log(s+iA)\), integrate this inequality over \(t\in[s,\infty)\). The scalar identity is the principal log integral with \(1/(1+u)\) subtracted before comparing the two operators, \(u=t-s\). Thus the diagonal log difference is at most \(C s^{-1}(\delta_x+e^{-csR})\).

If \(R=C_B s^{-1}(1+\log\beta)\) and the boxes fit in the torus, the lexicographic strip estimate \(\sum_x\delta_x^2\le CR^6 E_W\) gives the genuinely fieldwise comparison
\[
 |\log p_\lambda(U)-\log p_{\lambda,F}|
 \le CV\big[\lambda^{-2}(1+\log\beta)^3\sqrt{E_W/V}+\beta^{-B}\big].
\]
Here the fixed exponent \(B\) is obtained by increasing \(C_B\), for any fixed inverse-power choice of \(\lambda\). The identity uses compressed diagonal traces and separate gauge conjugations at each site; it never assumes weak links globally. For \(\beta\) proportional to \(\log N\) and the choices below the boxes fit for all sufficiently large \(N\).

## Pressure implication, with named inputs

Retain the earlier native hypotheses on the same ensemble: bare half-\(\beta\) log ratio bounded by \(C V\), massless comparison \(Z_0\ge p_{0,F}Z_{\rm bare}e^{-CV\alpha_\beta}\), and free AP inverse-square sum bounded by \(CV\). Define \(b(\lambda)=C\lambda^{-2}(1+\log\beta)^3=o(\sqrt\beta)\). The bare chord estimate and Young's inequality, with the change of inverse temperature of order \(b(\lambda)\sqrt\beta\), now yield
\[
 \log \frac{\mathcal Z(\lambda)}{Z_0}
 \le CV\left[\alpha_\beta+\lambda+
 \beta^{-1/2}\lambda^{-2}(1+\log\beta)^3+\beta^{-B}\right].
\]
In particular \(\lambda=\beta^{-1/6}(1+\log\beta)\) balances the last two leading regulator terms, producing \(O(\beta^{-1/6}(1+\log\beta))\) apart from \(\alpha_\beta\). The polynomial locality argument spent \(\lambda^{-4}(1+\log\beta)^6\) in the fieldwise coefficient; the complex-resolvent estimate spends \(\lambda^{-2}(1+\log\beta)^3\). The cap in the estimate \(\gamma=c\min(t,1)\) makes the tail integral to infinity uniform.

This is a pressure comparison at an **auxiliary** squared floor, not any movement of the physical floor. The earlier \(q_0\) same-source Jensen bound may use the improved numerator. For the previously obtained \(\alpha_\beta\) rate, \(\alpha_\beta\) can still dominate. The unnormalized physical-floor inverse trace, native signed complement, and original endpoint transfer remain open.
