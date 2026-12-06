# B08.5: chiral paired contact excess controls the one-deflated separated bulk

Use the actual half-normalized overlap pivot \(A=D+\alpha P\), \(P=Q^\dagger Q\), \(\alpha=(bc_b)^{-1}\), with the same original conditional gauge law and original raw body \(p=\operatorname{Pf}(CA)\). Here \(\Gamma\) is the original self-adjoint chirality, \(\Gamma^T C=C\Gamma\), \(C\) is skew unitary, and \(A^T C=CA,\ A^\dagger=\Gamma A\Gamma\). All estimates are at fixed physical resolution (bounded terminal rank \(r=\operatorname{rank}P\) as the fine cutoff increases). No input from a different gauge background is used.

Consider real physical multiplication profiles \(f,g\) with disjoint supports. Signs are retained in every true coefficient. Only the majorizing contacts use \(H_+=|f|P_+\), \(H_-=|g|P_-\), where \(P_\pm=(I\pm\Gamma)/2\). These are not changes to the fine mass spurion or to its original width, and need not be finite rank. Denote the three unnormalized **same-field comparison** Pfaffians by \(p_+,p_-,p_{+-}\), obtained by adding \(H_+,H_-\), or both to \(A\). Use the same charge orientation for every body. On regular fields define the paired relative excess
\[
  \mathcal E_{+-}(f,g)= p\left[\frac{p\,p_{+-}}{p_+p_-}-1\right].
\]
Define \(\mathcal E_{+-}(g,f)\) using the two exchanged spatial profiles, without exchanging the sign labels of the external operator. These normalizations are pointwise inside the original integral; a ratio of four separately integrated pressures is not the same quantity.

## A quaternionic crossed determinant

On a regular field set \(S=A^{-1}\), \(R=(S+S^\dagger)/2\ge0\), \(K=(S-S^\dagger)/2\). The matrix \(R\) preserves chirality and \(K\) exchanges it. The chiral diagonal \(R_{\pm\pm}\) inherits \(R^T C=CR\). Factor
\[
 I+(H_++H_-)^{1/2}S(H_++H_-)^{1/2}
 =\begin{pmatrix}B_+&X\\-X^\dagger&B_-\end{pmatrix},\qquad
 B_\pm=I+H_\pm^{1/2}R_{\pm\pm}H_\pm^{1/2},\quad
 X=H_+^{1/2}K_{+-}H_-^{1/2},
\]
as a block matrix in the two chiral spaces. In the displayed blocks the square roots are restricted to the indicated spaces, so the identities include the unmarked directions. Put \(Z=B_+^{-1/2} X B_-^{-1/2}\). Ordinary determinant factorization, the skew Pfaffian identity and the same positive orientation give
\[
 \frac{p\,p_{+-}}{p_+p_-}=\det(1+Z^\dagger Z)^{1/2}.
\]
In a chiral orthonormal basis \(C\) is the corresponding congruence \(C_+\oplus C_-\); the antilinear maps \(J_\pm=C_\pm^{-1}\mathcal K\) satisfy \(J_\pm^2=-I\). The weighted even blocks commute with these maps and \(X\) anticommutes as an intertwiner: \(J_+X=-XJ_-\), from \(K^T C=CK,\ K^\dagger=-K\). Consequently \(Z^\dagger Z\) has even multiplicities, and the right side is a product of \(1+s_j^2\) over one slot per pair. In particular
\[
      \mathcal E_{+-}(f,g)\ \ge\ \frac{p}{2}\,\|Z\|_{\mathrm{HS}}^2 .
\]
This is also why two opposite-chiral contacts are necessary: adding only one of them cancels exactly in the normalized diagnostic. The very large diagonal source factors for broad contacts do not enter this normalized crossed determinant.

## Removing only finitely many true rows of the majorant

Write the actual \(S=S_1+S_R\), removing one smallest skew Takagi pair as in [the literal spurion calculation](B085_LITERAL_LOCAL_SPURION_TERMINAL_PFAFFIAN_AND_MARK_SCALES.md). On regular fields \(\|S_R\|=1/s_2(A)\), where \(s_i\) counts one slot per skew pair in increasing order. Write \(D_2(A)=p/(b^2s_1s_2)\). The actual even defect \(R-I=\alpha(1+\alpha)S^\dagger P S-\alpha(S^\dagger P+PS)\) has rank at most \(3r\).

Let \(E_+\) project off the joint span of the range of \(H_+^{1/2}(R-I)_{++}H_+^{1/2}\) and the range of \(H_+^{1/2}(S_1)_{+-}H_-^{1/2}\). Define \(E_-\) analogously using the even defect in the minus space and the right supports of the same rank-two cross matrix. The codimensions are at most \(3r+2\) each; no alignment is assumed. From the **quadratic form compression**, without assuming \(E_\pm B_\pm=B_\pm E_\pm\),
\[
 \|B_+^{1/2}E_+\|^2\le1+\|f\|_\infty,\quad
 \|B_-^{1/2}E_-\|^2\le1+\|g\|_\infty .
\]
This prices the projected block \(E_+ X E_-\) via \(X=B_+^{1/2}ZB_-^{1/2}\). On this projected block the discarded pair contributes exactly zero, so it is also the projected true weighted \((S_R)_{+-}\). The remaining two strips have rank at most a fixed multiple of \(3r+2\); they use the actual \(S_R\), rather than the full \(S\). Their raw squared Hilbert–Schmidt cost is at most
\(C_r p\|f\|_\infty\|g\|_\infty/s_2^2\le C_r b^2\|f\|_\infty\|g\|_\infty D_2\).
Thus, for \(L_R=S_R-I\), the two off-diagonal chirality blocks of \(|f|^{1/2} L_R |g|^{1/2}\) are controlled by the two \(\mathcal E_{+-}\)'s plus this fixed-rank error. In the other orientation use \(\mathcal E_{+-}(g,f)\) since \(K_{-+}=-K_{+-}^\dagger\). Each same-chirality block of \(L_R\) is itself rank \(\le3r+2\) and has norm \(\le1+s_2^{-1}\). The pivot \(A\) has uniformly bounded norm, so the same raw deflation price applies to those blocks as well. In all,
\[
\begin{split}
 p(\|\,|f|^{1/2}L_R|g|^{1/2}\|_{\mathrm{HS}}^2
  +\|\,|g|^{1/2}L_R|f|^{1/2}\|_{\mathrm{HS}}^2)
 &\le C(1+\|f\|_\infty)(1+\|g\|_\infty)
     [\mathcal E_{+-}(f,g)+\mathcal E_{+-}(g,f)]\\
 &\quad+C_r b^2\|f\|_\infty\|g\|_\infty D_2(A).
\end{split}
\]
The proof only strips the finite-rank defect in the estimate: neither actual profile nor source matrix is modified in the original derivative. The supports are disjoint in the target application; the Hilbert–Schmidt bound itself permits intersecting supports.

For the **raw mixed scalar** this covers the sole remaining bulk in the exact one-pair reduction. Use the product bound by the average of the squares in the left side. With true broad physical amplitudes \(O(1/b)\), the remaining deflation term costs \(O(D_2)\). A uniform original-law bound of the two normalized positive crossed excesses would therefore give the actual separated bulk scale. This reduction does not establish that bound or all remaining mass-identification hypotheses.

## Exact zeros and why a different normalization is not acceptable

With at most two null skew pairs, use the original reducing kernel \(\Pi_0\) and put \(A_\varepsilon=A+\varepsilon\Pi_0\) at a fixed field. It is charge-/chirality-compatible. The even defect rank bound increases by at most four, not by the whole box; exact raw derivatives are limits of the same Pfaffian polynomials. Define each nonnegative crossed excess on that field by the one-sided positive regularized limit, which is finite: \(p_\varepsilon/p_{\pm,\varepsilon}\le1\), so \(0\le\mathcal E_{+-,\varepsilon}\le p_{+-,\varepsilon}\). It is rational in the Pf polynomials, hence the bounded one-sided limit exists. At three or more original null pairs the literal two-mark scalar coefficient is zero, so those fibers can be excluded in this particular coefficient bound, but not omitted from any other observable that saturates more pairs. This treatment retains the vacuum-null raw contribution exactly through the same cutoff. It gives no permission to replace the crossed excess by a normalized inverse moment or by a determinant from a new gauge law.

The finite replay checks the determinant/rank core and labeled pin masks. It does not estimate the original crossed pressure. No B08.5 gate or score change.
