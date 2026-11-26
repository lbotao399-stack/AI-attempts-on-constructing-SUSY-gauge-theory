# Test for a source-null separator in the complete Schur-score chart

This source audit uses cloud-local pinned source readbacks: `q_transport_scope.md`, `hit_schur_score_worksheet.md`, `hit_restore_normalization.md`. Their anchors are [W2 bare operator and collar](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md#L34-L101), [tagged normalized law/readback](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L85), and [#156 §§5–7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L413-L621). It does not identify physical activity values.

## Reads required for a real test

| object | literal dependency implicated by the pins | why an endpoint-only separator is not licensed |
| --- | --- | --- |
| Complete Schur \(F\) | Original source legs/signs; each centered cell \(Q\) reads *all* signed shortest paths in the cell; the Schur, mixed, and contact coefficients contain \(M^{-1}\) | Even though \(M\) is sparse and bare compressed \(Q^\sharp Q\) is cell-local, the complete \(M^{-1}\) is not the single compressed inverse. Long residual walks must be included or proved negligible per label. |
| One noise score \(S_b\) | The fixed differentiated coarse \(b\), ordered direction and tagged prediction inverse \(Q_b(U,t)^{-1}\) in #156 (23)–(24) | Coarse \(b\) is not a fine-link read set; need the selected tag's true prediction reads and the active choice/likelihood data. The tagged prediction \(Q_b\) is not the fermionic block \(Q\). |
| Normalization | Original body, physical Pfaffian as appropriate, and same tagged \(\rho_{k-1}(V)\) denominator | A sparse integrand alone does not make the restored probability factorize conditionally. Normalized denominators cannot change with the chosen sector. |
| Restoration | Original hard flags, copy data and signed row identity, with complete union of reads | Overlap terms keep both original flag reads even if they cancel at a single source value. Applying a separator to separately renormalized sectors or to single rows stripped of these flags is a different probability. |

An algebraic guard against the first omission is the exact derivative \(\partial_e M^{-1}=-M^{-1}(\partial_e M)M^{-1}\). For a fixed transport endpoint functional, a remote bond can appear via both propagators even when its explicit derivative in both \(Q\) factors vanishes. The available bare estimates may help bound this, but do not prove strict support locality for the full mixed coefficient.

## A source-null criterion that can actually be audited

After restoring all signed **unnormalized** numerator rows and the common base mass, let \(P\) denote that positive original tagged probability. For one tested coefficient \({\cal R}=E_P K+\operatorname{Cov}_P(F,S_b)\). If \({\cal G}\) contains the complete reads making \(F\) measurable, then the exact mixed contribution is
\[
 E_P K+E_P\!\left[F\big(E_P[S_b\mid{\cal G}]-E_P S_b\big)\right].
\]
Thus a sufficient source-null test is \(E_P[S_b\mid{\cal G}]=E_P S_b\) plus \(E_P K=0\). For all bounded \({\cal G}\)-measurable projected test coefficients, vanishing covariance is equivalent to that constant conditional score (take indicator tests). For only the single fixed \(F\), orthogonality to the residual conditional score is sufficient and strictly weaker; zero of that one number is not source stability. This one-score test concerns the first mixed derivative; stronger deformed conditional noise ratios or higher jets require their own bounds. If \({\cal G}\) is instead a smaller separator, then one must account for residual conditional covariance; an arbitrary disjoint split is not sufficient.

For analytic auxiliary score ratio \(R(z)=\mathrm{noise}(V(z))/\mathrm{noise}(V)\), the **all-\(z\)** source-null criterion against all bounded fixed \({\cal G}\)-measurable tests is \(E_P[R(z)\mid{\cal G}]=E_P R(z)\) on the accepted collar with nonzero denominator, by the same duality. At \(z=0\) its zeroth value is tautological, not evidence of equality at first order. With an actual localized split \(F=F_{\cal G}+T\), condition only the first term and pay the tail separately: for each scalar coefficient,
\[
 |\operatorname{Cov}(F,S_b)|
 \le \|F_{\cal G}\|_\infty\,\|E[S_b\mid{\cal G}]-ES_b\|_1
      +\|T\|_\infty\,E|S_b-ES_b|.
\]
This can be cheap if the original price of \(T\) is quantitatively small; swapping in zero is invalid. Include \(EK\) in the price. For termwise application before signed summation, use each original row's flag/read union and regularity; do not infer zero absolute Hit weights from cross-label signed cancellation.

## New exact fixture: projector support is not Schur support

In the synthetic five-site symmetric tridiagonal matrix with diagonal 4 and negative nearest-neighbor edges, switch the remote last bond \(3\leftrightarrow4\) from 1 to 2. Neither local endpoint observable \(Q=e_0^T\) nor the site-zero stencil changes; the matrix is SPD in both cases by strict diagonal dominance. The complete scalar Schur piece \(3-3e_0^TM^{-1}e_0\) takes the distinct exact values \(571/260\) and \(112/51\). Its remote-bond derivatives are exactly \(-1/25350\) and \(-1/7803\). One score \(S_b=-1,+1\) under a common two-state normalized base gives a nonzero mixed coefficient \(-1/26520\) (no direct contact). If the purported local separator sees only near-site data, its score projection is constant; it gives the wrong zero because the true Schur is not measurable there. The full fixture is not Wilson physics, but falsifies a deduction from matrix sparsity and endpoint support alone.

Next physical test: require original Schur/source row and all actual score/tag/restore read lists; bind one fixed original base measure and evaluate the conditional score residual or proved mark-ratio identity on the *complete* Schur reads, with an explicit contact and inverse-tail price if localized. These data are absent from the pinned packet. Replay `python3 hit_source_null_separator.py` (exact rational solves).
