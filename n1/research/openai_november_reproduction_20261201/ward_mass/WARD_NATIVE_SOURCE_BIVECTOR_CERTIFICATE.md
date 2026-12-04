# Source-compressed residual certificate for the native signed Ward cofactor

Consider one actually drawn exterior/tape evaluation under the original AP Wilson–Majorana law (including an original conditional update if used). Denote its real skew precision by \(M\), with the original common oriented Pfaffian \(p(M)\). Stack the **actual** complete signed source tape columns into \(R\), with one column for each needed left or right leg, and put the real native color, Clifford, time/origin, mixed-leaf and pilot shear coefficients into a small skew matrix \(H\). This is purely source-side bookkeeping: any linear combination of entries of \(R^\mathsf TM^{-1}R\) has such an \(H\) by skew symmetry, including spin/clock rows of both original Ward determinants, after separating any vacuum-only scalar or original contact terms that are not this two-leg cofactor. No pairing not originally present in the tape is inserted, and no contact is deleted. Define
\[
 C(M,R,H)=p(M)\langle H,R^\mathsf TM^{-1}R\rangle_F
\]
at invertible \(M\), with its ordinary undivided polynomial extension at a singular field. The adjugate is the skew Pfaffian cofactor matrix, not the determinant adjugate or an absolute vacuum. Multipliers from a positive sampling law are kept separately; this theorem certifies mark evaluation, not the sampling or an independent exterior law.

## Calculate only the skew residual that the original contraction sees

For **any** approximate simultaneous solve \(X\), set \(E=R-MX\) and
\[
 C_0=p(M)\langle H,R^\mathsf TX-X^\mathsf TR+X^\mathsf TMX\rangle_F,\qquad Z=EHE^\mathsf T.
\]
The exact residual identity is
\[
 C-C_0=\langle Z,\mathcal P(M)\rangle_F,\qquad \mathcal P(M)=p(M)M^{-1}
\]
where \(\mathcal P\) uses the polynomial cofactor extension. To prove it, expand \((MX+E)^\mathsf TM^{-1}(MX+E)\), using \(M^\mathsf T=-M\), and contract with the full signed \(H\). At every fixed cutoff the resulting identity is polynomial in \(M,R,H,X\), so it holds also at Pfaffian zeros (no assumption of continuity of a solver choice \(X\) is needed). This enables a non-divided residual test if \(p\) is available by a directed bordered or Pfaffian evaluation. Numerical interval errors of \(C_0\) and \(R,X,E\) are included, not treated as exact because their floating values are small. A Pfaffian zero alone does **not** imply the cofactor is zero.

Consequently
\[
 |C-C_0|\le \|\mathcal P(M)\|\,\|Z\|_* .
\]
If invertibility and the native singular lower bound \(g>0\) are certified, \(\|\mathcal P(M)\|\le |p(M)|/g\), with absolute value used only as an error radius. A bound valid even at zeros: for the skew singular values \(\sigma_1,\ldots,\sigma_n\) counted once per conjugate pair in descending order for a \(2n\)-dimensional matrix, 
\[
 \|\mathcal P(M)\| = \prod_{i=1}^{n-1}\sigma_i .
\]
This follows by the real orthogonal \(2\times2\) skew block form and polynomial continuation (including when several \(\sigma_i=0\)); the sign of the orientation does not affect the norm. Certified upper bounds on ordered \(\sigma_i\) are usable in this product. The cheaper \(\|M\|^{n-1}\) is often too large in full-lattice units. Do not swap to a small selected precision unless its exact Schur representation, native source maps and oriented exterior factors are verified.

The contraction is evaluated **before** bounding the residual; a sum \(\sum_{ij}|H_{ij}|\|E_i\|\|E_j\|\) can be much larger. Define \(G=E^\mathsf T E\). A small tape-space norm certificate is
\[
 \|Z\|_* \le \sqrt{\,\min(\operatorname{rank}H,\operatorname{rank}E)\,
                           \operatorname{tr}(H^\mathsf T G H G)\,}.
\]
One can use an integer rank upper bound and compare only squared rational interval quantities. The right norm is zero whenever the original \(Z\) vanishes. Alternatively, in a certified true source-side orthogonal compression, diagonalize \(G^{1/2} H G^{1/2}\), whose nonzero singular values are exactly those of \(Z\) by the polar decomposition of \(E\). This works also for singular \(G\). For one skew pair \(H=u v^\mathsf T-v u^\mathsf T\) this reduces to
\[
 \|Z\|_*=2\sqrt{\|Eu\|^2\|Ev\|^2-\langle Eu,Ev\rangle^2}.
\]
A collinear residual (or an exact cancellation of paired source planes) makes the contracted correction vanish even if no individual solve has converged. Conversely, empirical collinearity is not a proof; certify the Gram or keep an outward enclosure. A relative precision goal can use this bivector norm to stop an iterative multi-RHS solve, but using it for adaptivity does not alter which field or history is sampled.

## Exact small-block elimination and preservation of the history law

For a valid selected update with \(M=\left[\begin{smallmatrix}A&B\\-B^\mathsf T & D\end{smallmatrix}\right]\) and invertible skew \(A\), the block triangular unit determinant congruence with upper-right block \(-A^{-1}B\) gives \(A\oplus S\), \(S=D+B^\mathsf TA^{-1}B\). It sends \(R\) to \(R_A\oplus (R_D+B^\mathsf T A^{-1}R_A)\). Thus the exact original contraction is \(p(A)\) times the sum of the \(S\)-block oriented cofactor and the \(A\)-block inverse reading multiplied by \(p(S)\), in the displayed order of native entries. The bound above works directly in that \(S\)-block, retaining vacuum factors and the \(A\)-block reading. If \(S\) is singular, use the cofactor product bound and polynomial identity, not a divided pivot. If even the eliminated block has no certified inverse, this specific Schur reduction is unavailable. One may also use a known invertible metric congruence \(LML^\mathsf T\), with sources \(LR\) and the oriented prefactor \(1/\det L\); capture all error in the same original units.

Center fibers or conditional Haar quadrature are taken on the original normalized conditional gauge factors, with the sign in the cofactor. If the same exterior is evaluated at multiple center labels, skew precision is center-blind and the label-dependent full \(H\) weights can first be averaged on a common source basis (or the bilinears expanded into explicit parity components and stacked). This step uses the exact conditional character averages, never independent approximations for crossing terms. For unrelated gauges this does **not** factor Pfaffians. For directed pilot shears, form each desired contracted \(H\) before the residual norm, keeping the independent pilot fixed. Bound each raw evaluation error \(e_j(U)\) pointwise; to infer an average from a deterministic directed replay add the weighted integral of that radius, and for a statistical actual evaluation include the measured or proved radius cost in the original raw mean enclosure. Only after those raw means are bounded use the original independent-history determinants. No mark is divided by its local vacuum. No near-flat norm bound is reused on uncontrolled exteriors.

The companion replays the algebra for nonsingular and singular real skew matrices, exact Schur orientation/source compression, Frobenius identity and strict rank-one/near-parallel cancellation examples. No actual ambient nonflat statistical sample, score change or proof-gate closure is claimed.

The exact companion executed 2,581 checks and includes 69 singular configurations with nonzero cofactor.
