# C16 exact two-soft-line star anchor

Conditional local result, not a native coverage estimate. Take the fixed-energy two-quaternionic-line space \(\mathcal K\) and row
\[
 B(R)=L+(R\otimes I)M,\quad R=\operatorname{Ad}u\in {\rm SO}(3).
\]
Assume the rotating part acts through standard adjoint copies, and use the \(J\)-port inner product on \(\mathcal K\) when it is nondegenerate. Thus the two test coordinates are normalized by local visibility rather than total volume. Write \(G=B^\dagger B\), \(S=L^\dagger L+M^\dagger M\), and let \(H_{ab}=L^\dagger(E_{ab}\otimes I)M+M^\dagger(E_{ba}\otimes I)L\). Orthogonality of \(R\) cancels the apparently quadratic term exactly: \(G=S+\sum_{ab}R_{ab}H_{ab}\). For two quaternionic lines the Moore determinant is
\(\Delta(G)=\frac12[(\operatorname{tr}G)^2-\operatorname{tr}(G^2)]\), with the real quaternionic trace. In particular
\[
 {\mathbb E}_{R}\Delta(G)=\Delta(S)+\frac16\sum_{ab}
  [(\operatorname{tr}H_{ab})^2-\operatorname{tr}(H_{ab}^2)].
\]
This is exact at twelve rotations: take the three cyclic coordinate permutations multiplied by the four diagonal sign matrices of determinant \(+1\). Averaging signs kills the linear terms and all off-row correlations, while the three permutations make an entry's squared mean \(1/3\) and no two different entries in the same row nonzero together. Thus these twelve rotations have exactly the Haar first and second moments. If the displayed mean is at least \(d_0>0\), one of the twelve has \(\Delta\ge d_0\). A uniform bound on \(\operatorname{tr}G\) then gives the quantitative squared lower singular value \(\lambda_{\min}(G)\ge d_0/\operatorname{tr}G\). The four Pauli sign rotations alone cannot replace this test: take \(L(q_1,q_2)=e_1(q_1+q_2)\), \(M(q_1,q_2)=e_1(q_1-q_2)\). Their averaged Gram is \(2I\) but every one of those four rows has rank one.

**Rank-one suppliers.** Suppose \(L=\ell\lambda\) and \(M=v\mu\) with unit output vectors and independent quaternionic linear functionals; let \(F=(\lambda,\mu)\). Then
\[
 \Delta(G(R))=\det_{\mathbb H}(F^\dagger F)(1-|\langle\ell,Rv\rangle_{\mathbb H}|^2),
 \qquad
 {\mathbb E}|\langle\ell,Rv\rangle_{\mathbb H}|^2
   =\tfrac13\sum_{ab}|\langle\ell_a,v_b\rangle_{\mathbb H}|^2\le\tfrac13.
\]
Thus relative conditioning of the two input functionals alone pays a uniform rank-two determinant margin on the full orbit. The twelve-rotation conclusion requires that the winning point belong to the admissible star branch; the full-orbit mean is not a branch-restricted lower bound.

**Return to original auxiliary.** With \(T\) the fixed baseline energy and \(\|Ju_\perp\|\le C\|T^{1/2}u_\perp\|\) on the complementary spectral space, the winner gives \(\|Ju_\mathcal K\|\lesssim\|B(R)u_\mathcal K\|\). If the varying row factors through \(J\), the complementary estimate then gives \(\|Ju\|\lesssim\|B(R)u\|+\|T^{1/2}u\|\). This is relative coercivity on the added support \(P\subseteq J\), without a uniform global gap. If \(A_{\rm fix}+P\) is invertible, \(\Re A_{\rm fix}\gtrsim P\) implies invertibility of \(A_{\rm fix}\); testing \(u=A_{\rm fix}^{-1}Pv\) gives a uniform bound on \(P A_{\rm fix}^{-1}P\). The determinant lemma pays a fixed-rank Pfaffian anchor. This does not show the actual law supplies these relative hypotheses, that the winning witness lies in every relevant branch, or that the true second-layer gate is closed.

## Covariance suffices for this specific two-line orbit

In fact on this standard-adjoint row, \(S\succ0\) pays a determinant margin without a separate rank-one factorization. Normalize the two inputs by \(S^{-1/2}\), so that \(S=I\), and write \(T_R=L^\dagger R M\), \(X_R=T_R+T_R^\dagger\). Splitting the two suppliers into their three Cartesian components,
\[
 \mathbb E\|T_R\|_{\rm HS}^2
  =\tfrac13\sum_{ab}\|L_a^\dagger M_b\|_{\rm HS}^2
  \le\tfrac13\|L\|_{\rm HS}^2\|M\|_{\rm HS}^2\le\tfrac13.
\]
All Hilbert–Schmidt norms are quaternionic, and the last inequality uses total squared norm \(2\). Thus \(\mathbb E\operatorname{tr}(X_R^2)\le4/3\). For a Hermitian \(2\times2\) quaternionic matrix \(\Delta(X)\ge-\frac12\operatorname{tr}X^2\), by its two real eigenvalues. Using \(\mathbb E X_R=0\) gives \(\mathbb E\Delta(I+X_R)\ge1/3\). Undoing the normalization gives \(\mathbb E\Delta(G)\ge\Delta(S)/3\). At the winning rotation \(G\preceq2I\) in normalized coordinates, so \(\lambda_{\min}(G)\ge1/6\) using the upper bound \(2\) on the other eigenvalue. This special result does not apply to generic velocity pencils or higher soft rank.

If the admissible branch contains a full Cayley-coordinate ball of radius \(0<r\le1\) about its center, one can instead find a witness inside that ball. On the Cayley chart centered there, \(\Delta(G)=P(x)/(1+|x|^2)^2\) with \(\deg P\le4\). The global supremum is at most an absolute constant times the largest coefficient of \(P\), since every degree-\(\le4\) monomial divided by this denominator is bounded (use continuity on the omitted angle-\(\pi\) set). In the ball, scaling \(x=ry\) and finite-dimensional polynomial norm equivalence bound the supremum of the nonnegative \(\Delta\) below by \(c r^4\) times that coefficient norm. This yields an admissible determinant margin \(c r^4 \Delta(S)\), without assuming a design rotation belongs to the branch. Actual branch-cap coverage and uniform relative conditioning remain to be shown.
