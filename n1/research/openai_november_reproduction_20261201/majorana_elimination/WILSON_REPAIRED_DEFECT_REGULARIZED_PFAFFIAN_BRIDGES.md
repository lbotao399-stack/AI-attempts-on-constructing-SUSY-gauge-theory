# Pfaffian bridge envelopes through singular repaired defect blocks

The [connected determinant expansion](WILSON_REPAIRED_DEFECT_CONNECTED_WALKS.md) assumes separated signed Schur gaps. An **absolute** two-cluster envelope remains valid even at exact local zeros. It controls oriented Pfaffians themselves and does not form an inverse of a soft isolated block.

## A skew block theorem

Let
\[
 M=\begin{pmatrix}A&C\\-C^{\mathsf T}&B\end{pmatrix},\qquad
 A^{\mathsf T}=-A,\quad B^{\mathsf T}=-B,\quad
 \|A\|,\|B\|\le1.
\]
Use fixed slot order (first block, then second) and allow both block sizes to be odd or both even. Let \(s_1,\ldots,s_r\) be the singular values of \(C\) and \(e_k(s)\) their elementary symmetric polynomial. Scale both cross blocks by \(z\) and write \(\operatorname{Pf}M(z)=\sum_k a_k z^k\). Then
\[
 |a_k|\le e_k(s),\qquad
 k\equiv\dim A\equiv\dim B\pmod2,\quad k\le r.
\]
To see this, choose independent unitary congruences on the two blocks sending the rectangular \(C\) to its real rectangular singular diagonal (transpose, not adjoint, on the right). They preserve the local operator norms and change the global Pfaffian by a fixed unit phase. Cross edges in a matching are then a subset of distinct singular axes. For a prescribed subset the remainder factors into one local principal-minor Pfaffian in each block, up to an ordering sign. Each has magnitude at most one: its square is the determinant of a skew principal compression with operator norm at most one. This proves the coefficient bound, including singular local blocks.

For even blocks, \(a_0=\operatorname{Pf}A\,\operatorname{Pf}B\). Thus
\[
 |\operatorname{Pf}M(1)-a_0|
 \le \sum_{k\ge2,\ k\text{ even}} e_k(s)
 \le \cosh(\|C\|_1)-1 .
\]
For two odd blocks, the remainder after the actual one-bridge term has upper bound \(\sinh(\|C\|_1)-\|C\|_1\). These are valid also on inserted-pin skew matrices when their **local blocks including the pins** obey the stated normalized operator bounds. A two-pin mark split one per cluster has odd block parity; if its one-bridge term has an independent exact cancellation, the same envelope bounds the remaining marked expectation. Do not apply the odd bound to a ratio with an absolute Pfaffian denominator.

## Repair application with a regularized envelope

Let \(W=\left(\begin{smallmatrix}W_1&E\\E^\dagger&W_2\end{smallmatrix}\right)\) be the signed first-order Schur matrix of a genuinely repaired full AP reference, as in [the exact orientation formula](WILSON_REPAIRED_DEFECT_PFAFFIAN_INERTIA.md). To retain the skew form, write the block-diagonal quaternionic structure as \(J_i=\mathcal J_i\) followed by complex conjugation, \(\mathcal J_i^{\mathsf T}=-\mathcal J_i\), and use \(W\mathcal J\). With any \(\eta_i>0\) define \(F_i=(|W_i|+\eta_i I)^{-1/2}\) and \(\Pi_i=\det(|W_i|+\eta_i I)^{1/2}\). Since \(F_i\) commutes with the antiunitary, the congruence \(F(W\mathcal J)F^{\mathsf T}\) has local skew blocks of norm at most one, cross block \(F_1 E F_2\mathcal J_2\), and Pfaffian scaling \((\Pi_1\Pi_2)^{-1}\). Consequently
\[
 \left|\operatorname{Pf}(W\mathcal J)
 -\operatorname{Pf}(W_1\mathcal J_1)\operatorname{Pf}(W_2\mathcal J_2)\right|
 \le \Pi_1\Pi_2 \bigl[\cosh(\|F_1 E F_2\|_1)-1\bigr].
\]
This concerns the determinant prefactor after taking out the fixed full-reference Pfaffian and the fixed finite \((-B^{-1})\)-denominator in the actual Wilson ratio. Those prefactors are not estimated or replaced by unsigned probability weights. To verify orientation algebraically, the signed quaternionic Pfaffian \(\operatorname{Pf}(W\mathcal J)/\operatorname{Pf}\mathcal J\) is the product of one eigenvalue per Kramers pair (equal by inertia and determinant off the zero set, and continuous at zero); dividing by the same expression for \(-B^{-1}\) reproduces the physical ratio on the genuinely repaired class.

One may use \(\|F_1EF_2\|_1\le\|E\|_1/\sqrt{\eta_1\eta_2}\). Thus separation with sufficiently small cross norm preserves a quadratic **absolute** error at positive regularization, without demanding an inverse or stable sign on individual blocks. The tradeoff is explicit: taking \(\eta_i\) small reduces the envelope on isolated soft eigenvalues but weakens the bridge bound. A tiny or vanishing decoupled vacuum permits either sign under coupling; a relative scalar estimate needs a separate lower bound. It is not an estimate of the full Haar endpoint or of the native current signal.

Exact controls: with local two-dimensional skew magnitudes \(a,b\) and \(C=\mathrm{diag}(u,v)\), the expansion is \(ab-z^2uv\), including \(a=b=0\); the order-two envelope is attained. With two odd three-dimensional zero local blocks and diagonal \(C\), the sole term is \(-z^3\det C\), attaining the cubic envelope. Both use the same slot order.
