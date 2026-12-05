# One positive-reference solve for all literal uncut Ward pairs

Let \(A=C(D+aQ')\) be the actual source-complete positive reference used in the uncut Ward reconstruction. Work on its invertible locus; the prior undivided reference bound handles certified zero-reference cases, whereas a failed numerical pivot does not identify that locus. Choose the charge-paired basis adapted to \(Q'\) and let \(U\) select its \(q\) coordinates. Write the exact width removal as \(UJU^T\), where \(J\) is the invertible restricted skew of \(-aCQ'\). For a pair of ordered original source columns let \(V=UR\) in that same basis; use the original contraction sign and treat separately any plain vacuum/contact term. In particular no modified separated source or clock is introduced.

Put \(G=U^TA^{-1}U\) and \(K=J^{-1}+G\). For the normalized raw ordered coefficient,
\[
 \frac{\operatorname{Pf}\begin{pmatrix}A+UJU^T&V\\-V^T&0\end{pmatrix}}{\operatorname{Pf}A}
 =
 \frac{\operatorname{Pf}\begin{pmatrix}
 K &GR\\ R^TG &R^TGR
 \end{pmatrix}}{\operatorname{Pf}J^{-1}}.
\]
Successive Pfaffian Schur eliminations of the same augmented matrix prove the identity, first choosing the unaltered \(A\) or alternatively the update pivot \(J^{-1}\); only even-dimensional blocks are reordered. The target \(A+UJU^T\) and small matrix \(K\) need not be invertible.

A unit determinant congruence that subtracts the update columns from the source slots gives an exact expression in which the source columns and the two-slot contact no longer contain a computed inverse:
\[
 \frac{\operatorname{Pf}\begin{pmatrix}
 K&-J^{-1}R\\ -R^TJ^{-1}&R^TJ^{-1}R
 \end{pmatrix}}{\operatorname{Pf}J^{-1}}.
\]
Thus only \(G\), common to the physical source tape, is estimated by the fine solve. Dense symbolic source-pair enumeration is unnecessary: if \(B=-J^{-1}R\), \(c=(R^TJ^{-1}R)_{12}\), compute the ordered cofactor \(\mathcal C_{ij}(K)=\operatorname{Pf}(K)(K^{-1})_{ij}\) by minors, including on singular \(K\). The small Pf numerator is exactly
\[
  \operatorname{Pf}(K)c+
  \sum_{i<j}(B_{i1}B_{j2}-B_{j1}B_{i2})\mathcal C_{ij}(K).
\]
The formula follows first by Schur on invertible \(K\) and then as an equality of polynomials on all \(K\). Every source pair can use the same \(K\), Pf body and ordered cofactor matrix; no source-dependent refactor of the fine reference is required once the source-complete subspace has been fixed. If an additional row falls outside it, that is a different subspace or requires another projected solve.

For exact source-space \(u\), accretivity of \(M=D+aQ'\) gives \(a\|Q'x\|^2\le\operatorname{Re}\langle x,u\rangle\) at \(Mx=u\). Thus \(\|Q'M^{-1}Q'\|\le1/a\) without a uniform full-lattice gap; charge-paired unitary congruence preserves the corresponding skew block norm. For certified solves, if residual \(r\) is in \(Q'\), this also bounds the projected error by \(\|r\|/a\). A general residual includes an off-space component, for which that same bound is **not** justified; use a verified attached inverse bound, or explicitly bound the projected off-space residual response. Likewise, \(K\) may still be nearly singular, and a small coefficient requires directed arithmetic or a true independent replay. This is a deterministic implementation of the uncut mark and useful alongside Lobatto, not a signed estimate of its original gauge average.
