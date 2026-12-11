# Two-step source-block quadratic form and admission test

UTC 2026-12-11 08:12. Research checkpoint only; no change to C16 credit. Start from the normalized factor-three lifted retained-fermion Gaussian. Keep the original gauge history fixed; physical integration over it is separate.

## Exact intermediate elimination

Write the two compatible squared costs as
\[
 \lVert A\psi-\chi/\sqrt3\rVert^2+
 \lVert B\chi-\zeta/\sqrt3\rVert^2 .
\]
Set \(y=\chi/\sqrt3-A\psi\) and \(d=BA\psi-\zeta/3\). The costs are \(\lVert y\rVert^2+3\lVert By+d\rVert^2\). Completing the square yields
\[
 3\langle d,(I+3BB^\dagger)^{-1}d\rangle,
\]
with eliminated precision \(I/3+B^\dagger B\) in the original intermediate coordinate. The gauge history and shifted-source terms must be shared before differentiation. For the pinned tree-row supplier, each disjoint block has 81 orthogonal transports of coefficient \(1/9\); hence \(BB^\sharp=I\) with the actual algebraic sharp, also on the analytic chart. The residual becomes \((3/4)\lVert BA\psi-\zeta/3\rVert^2\). Thus the factor in the terminal subtraction is \(1/3\), not \(1/\sqrt3\). The determinant of the eliminated precision is gauge-independent in this isometric case because the rank is fixed. At the fermionic level use the polarized block identity with the original skew transpose, oriented Pfaffian, normalization and integrated source polynomial, not a bosonic Gaussian replacement.

The same fixed-history algebra also identifies the weight for any bounded nonisometric row: \(W=3(I+3BB^\dagger)^{-1}\). If \(\lVert B\rVert\le L\), then \(3/(1+3L^2)\,I\le W\le3I\), on real histories. It requires no inverse or lower singular value of \(B\).

## Sufficient admission condition

For normalized overlap \(\operatorname{Re}\langle u,Du\rangle=\lVert Du\rVert^2\). If the original gauge-history rows satisfy
\[
 \lVert Du\rVert^2+\lVert BAu\rVert^2\ \ge\ \eta\lVert u\rVert^2 ,
\]
then \(D+(BA)^\dagger W(BA)\) has least singular value at least \(\eta\min\{1,3/(1+3L^2)\}\), by real-part coercivity and Cauchy–Schwarz. For the exact isometric weight this simplifies to \(3\eta/4\). This is a sufficient fixed-history estimate, conditional on the new product-row inequality. The latter is not implied by single-block invertibility. In particular the second integration needs control of the induced gauge weights and the lifted top coefficient; the previous scalar body does not supply it. Remaining physical tuning and output-to-input admission are open.

The scalar square-completion identity passed 15,625 integer arithmetic comparisons without floating-point division.

Baseline: C16 original scope review at immutable 8ecdee4a745432d4ffd613b54054cffe6682b720, n1/research/joint60_20261211/reviews/joint_c16_acceptance_review.md; linked C04 original tree transport supplier at 1d383577891aae0fb515c86c5817da9657528b94.
