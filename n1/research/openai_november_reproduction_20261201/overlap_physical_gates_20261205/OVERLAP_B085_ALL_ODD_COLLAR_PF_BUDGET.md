# B08.5: exact Pfaffian budget for the odd collar at all even source degrees

Use the original massless physical adjoint overlap operator with AP boundary conditions on a nonsingular admitted gauge history. Let \(I\) and \(B\) be the actual interior and time collar, and let \(C=C_I\oplus C_B\) denote the site-local unitary skew charge pairing (\(C^T=-C\)), so \(M=CD\) is skew. The principal \(D_I\) is invertible on every such history by GW accretivity. Write
\[
 A=D_I^{-1},\quad L=A D_{IB},\quad S=D_{BB}-D_{BI}AD_{IB},\quad
 E=LL^*=\operatorname{Re}A-1.
\]
In particular \(E\) is the actual positive interior escape form. These identities do not split disconnected interiors or remove source contacts.

## Exact source expansion

Schur-complement the skew matrix \(CD\), not its individual source modes. The skew Schur block is \(C_B S\) and the upper skew Gaussian block is
\[
 (M^{-1})_{II}=A C_I^{-1}+L (S^{-1} C_B^{-1}) L^T.
\]
The sign is plus: the lower skew off-diagonal block is minus the transpose of the upper block, while the principal inverse is skew. From the original GW identity \(D^{-1}+(D^{-1})^*=2\) one has \(S^{-1}=1+iK\) with \(K=K^*\) and odd chirality. Thus
\(B_0=C_B^{-1}\) and \(B_1=iK C_B^{-1}\) are separately skew; the first is the collar identity contact. For a matrix \(X\) of \(2k\) literal source rows, the all-odd collar term of degree \(2k\) in the complete source Pfaffian is precisely
\[
 \operatorname{Pf}(X L B_1 L^T X^T).
\]
The remaining coefficients (including odd/contact mixtures) are exactly those of \(\operatorname{Pf}[X(A C_I^{-1}+L B_0 L^T+zL B_1 L^T)X^T]\) at \(z=1\). This preserves the original ordered Berezin signs and is also valid for complex rows.

## Original collar Pf cancels all filtered poles of the all-odd term

Let \(s_j\ge1\) be the ordered, one-from-each-pair singular values of the skew matrix \(S^{-1} C_B^{-1}\), in nonincreasing order. Unitary \(C_B\) and normal \(1+iK\) give singular values \(\sqrt{1+\lambda^2}\) for \(\lambda\in\operatorname{spec}K\). The one-per-pair singular values of the skew \(B_1\) are therefore \(b_j=\sqrt{s_j^2-1}\), with the same ordering, and \(|p_S|=|\operatorname{Pf}(C_B S)|=\prod_j s_j^{-1}\).

Write \(Y=XL\). If \(Y\) has rank \(2k\), whiten using \(Z=(YY^*)^{-1/2}Y\). Then \(ZZ^*=1\) and both \(Z\) and \(Z^T\) have operator norm 1. The singular-value compression inequality bounds the ordered singular values of \(Z B_1 Z^T\) individually, and each skew singular value occurs twice. Squaring the Pf gives the determinant. Restoring the Gram factor by Pf congruence, including the rank-deficient case by continuity, gives
\[
 |p_S\,\operatorname{Pf}(X L B_1 L^T X^T)|
 \le \sqrt{\det(XEX^*)}\,
 \prod_{j\le k}\frac{\sqrt{s_j^2-1}}{s_j}
 \prod_{j>k}\frac1{s_j}
 \le \sqrt{\det(XEX^*)}.
\]
If \(2k\) exceeds the collar dimension, the Pf term vanishes identically. The inequality applies without requiring a divided **collar** gap nor paying a combinatorial Wick factor. To bound the full physical raw all-odd contribution one multiplies both sides by \(|p_I|=|\operatorname{Pf}(C_I D_I)|\) and integrates the actual gauge weight when the resulting escape budget is bounded. This statement concerns invertible interior/collar blocks; individual decomposed terms near singular histories are not assigned separate continuous limits without additional control. The original unsplit Pf insertion has its usual polynomial continuation. The estimate is absolute: it neither signs the mixed terms nor supplies an ambient lower bound relative to the physical Ward denominator.

Companion exact rational replay: 208 checks, including covariance/Schur sign, escape, odd skew, Gram inequality and rank saturation with nontrivial mixed source rows. These are small GW fixtures, not a full physical gauge integral.
