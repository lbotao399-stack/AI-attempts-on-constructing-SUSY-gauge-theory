# Heavy native cut: exact hard elimination before clipped soft whitening

Keep the original ordered regular multiplier and all pin/spill terms. Inside each side of the resulting complementary skew chart use a skew-Takagi frame and split regular pairs into hard \(\sigma\ge\lambda_A,\lambda_D>0\) and soft remaining pairs. Scale each hard pair by \(\sigma^{-1/2}\) (unit hard blocks), and clip soft pairs as in the adaptive cut bound. Treat an unpaired coordinate as soft. Moving the even hard blocks together introduces no extra permutation sign; restore the exact oriented congruence determinants.

In hard/soft order the normalized matrix is
\[
 S'=\begin{pmatrix}H&F\\-F^{\mathsf T}&L\end{pmatrix},\quad
 H=\begin{pmatrix}J_A&G\\-G^{\mathsf T}&J_D\end{pmatrix},\quad
 F=\begin{pmatrix}0&U\\-V^{\mathsf T}&0\end{pmatrix},
 \qquad
 L=\begin{pmatrix}A_s&Q\\-Q^{\mathsf T}&D_s\end{pmatrix}.
\]
Here \(J\) are block-unit skew forms, \(G\) is hard–hard, \(U\) hard-left to soft-right, \(V\) soft-left to hard-right, and \(Q\) soft–soft. Assume \(q=\|G\|<1\). Then \(H\) is invertible and the native signed Pfaffian is determined by the two exact identities
\[
 \operatorname{Pf}S'=\operatorname{Pf}H\,\operatorname{Pf}(L+F^{\mathsf T}H^{-1}F),\qquad
 r_H:=\frac{\operatorname{Pf}H}{\operatorname{Pf}J_A\operatorname{Pf}J_D}
 =\exp\!\left[\tfrac12\operatorname{Tr}\log(I+J_D^{-1}G^{\mathsf T}J_A^{-1}G)\right].
\]
The first follows by determinant-one block-triangular congruence; the second follows by eliminating \(J_A\) and comparing determinants, choosing exactly the branch continuous from \(G=0\). The logarithm converges on the entire cut interpolation \(|z|\le1\), \(G\mapsto zG\).

Let \(f=\|G\|_F\). The trace norm of the matrix inside the log minus \(I\) is at most \(f^2\), and its operator norm is at most \(q^2\). Hence
\[
 |\log r_H|\le\tfrac12 f^2\,\frac{-\log(1-q^2)}{q^2}
\]
with the continuous value at \(q=0\). The hard bridge error is quadratic in a **Hilbert–Schmidt** budget rather than requiring a trace bridge squared. In unwhitened chart coordinates
\[
 \|G\|_F^2\le (\lambda_A\lambda_D)^{-1}\sum_{x,y}\|B_{xy}\|_F^2
\]
because the hard projections are contractions and the hard scaling is bounded. Sum the squared native regular Green kernel for the last quantity, including the original projection geometry; if a further cluster elimination has already been applied, use its certified kernel instead. On disjoint physical four-dimensional coordinate sets at periodic distance at least \(R\), a bound \(C e^{-\mu d(x,y)}\) for each block gives at most \(C'\min(|A|,|D|)(1+R)^3e^{-2\mu R}\) before the floors. This estimate does not use the least soft singular value.

The two diagonal blocks of \(H^{-1}\) have norm at most \(1/(1-q^2)\), and the two off-diagonals at most \(q/(1-q^2)\) by the Schur inverse. Therefore the soft intra-side shifts have norms at most \(\|V\|^2/(1-q^2)\) and \(\|U\|^2/(1-q^2)\), respectively, and the soft cross update is exactly \(Q-V[H^{-1}]_{D_h,A_h}U\), with error at most \(q\|U\|\|V\|/(1-q^2)\). Its induced bridge is odd in \(G\), whereas intra-side shifts are even. In particular eliminating a hard block with zero hard–hard connection can induce same-side shifts but cannot generate any new soft bridge. No inversion or signed factorization of the effective soft block is used; its exact Pfaffian may have zeros or sign changes.

A sufficient physical route is to integrate the resulting pointwise hard factor error plus soft polynomial/cofactor error in the *original* signed partition units. E.g. with \(\widetilde L=L+F^{\mathsf T}H^{-1}F\), \(L_0=\mathrm{diag}(A_s,D_s)\), the normalized difference from the cut comparator is bounded by \(|r_H-1||\operatorname{Pf}\widetilde L|+|\operatorname{Pf}\widetilde L-\operatorname{Pf}L_0|\). Restore the exact clipped chart determinant factors, oriented regular multiplier and all transported pins before integration. In soft sectors this can be combined with the existing even-cut bridge estimate to preserve rank-one cancellation; the separate hard/soft triangle bound need not see it. No physical expected budget, Ward sign or score increase is inferred.

An exact 512-fixture finite-field replay passed 2,560 signed hard Pfaffian, full Schur Pfaffian, soft cross update and even/odd interpolation identities, with both odd and even soft side dimensions.

## Stronger symplectic loop criterion for one large hard channel

The sufficient \(q<1\) can be replaced by \(\epsilon<1\), where
\[
 \epsilon=\max\bigl(\|J_D^{-1}G^{\mathsf T}J_A^{-1}G\|,
                      \|J_A^{-1}GJ_D^{-1}G^{\mathsf T}\|\bigr).
\]
The two Schur diagonals of \(H^{-1}\) are bounded by \(1/(1-\epsilon)\); the off-diagonal bound is \(q/(1-\epsilon)\). The log ratio bound is \(\tfrac12\|J_D^{-1}G^{\mathsf T}J_A^{-1}G\|_1[-\log(1-\epsilon)/\epsilon]\). This follows from the same convergent series along \(zG\), since each loop acquires \(z^2\), rather than bounding each bridge independently. If \(G=G_1+T\) with \(G_1\) its leading rank-one singular part, either loop has trace norm at most
\[
 2s_1(G)\|T\|_F+\|T\|_F^2 .
\]
Indeed the rank-one self-loop is zero by skewness and each surviving product obeys the Hilbert–Schmidt product inequality. For exactly rank one, both loops vanish and the oriented hard factor equals one even when \(q\) is large. This statement concerns the hard factor; mixed legs can still induce soft updates. The full restored original-sign budget remains the physical target.

The separate large-channel integer replay also passed 512 checks of the small-loop and exact rank-one formulas.
