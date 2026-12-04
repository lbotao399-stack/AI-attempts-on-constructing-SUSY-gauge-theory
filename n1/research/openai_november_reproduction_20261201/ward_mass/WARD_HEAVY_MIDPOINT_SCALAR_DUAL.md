# Heavy native folded midpoint sign: exact two-parameter scalar dual

Use the original contrast \(P/Z_N^2=-D+\sum_s\int k_s(z)dG_{EB,s}\) in WARD_HEAVY_SIGNED_CROSS_CONTRAST.md, with \(D=a m_B-b e\), \(k_s(z)=k_0+k_1 z\), \(k_0=-s(m_B-e)\), \(k_1=b-a\) for the given spin. Keep original physical clock and both arcs. No actual clock values are supplied here.

Use \(u=z/(1+\sqrt{1-z^2})\), \(d\Sigma=dG/(1+u^2)\) as in WARD_HEAVY_FOLDED_MIDPOINT_CONE.md. Given only diagonal readings \(I_Y,J_Y,H_Y\), \(Y=E,B\), write the scalar moment matrix and localizer
\[
 A_Y=\tfrac12\begin{pmatrix}I_Y+H_Y&J_Y\\J_Y&I_Y-H_Y\end{pmatrix},
 \qquad \ell_Y=\tfrac12(J_Y-I_Y+H_Y).
\]
In a feasible case \(A_Y\succeq0,\ell_Y\ge0\). The unmeasured cross moments \(c_i=\int u^i d\Sigma_{EB}\) enter \(C=\begin{pmatrix}c_0&c_1\\c_1&c_2\end{pmatrix}\). The exact degree-two closed moment conditions: after permuting to group by source, the Hankel block is \(\begin{pmatrix}A_E&C\\C^\mathsf T&A_B\end{pmatrix}\succeq0\), and the localizing constraint is \(|c_1-c_2|\le r=\sqrt{\ell_E\ell_B}\). The first is equivalent to \(C=A_E^{1/2} K A_B^{1/2}\), \(\|K\|\le1\), including singular \(A_Y\) by restriction to their supports.

Take Frobenius pairings, and set \(M=\begin{pmatrix}k_0&k_1\\ k_1&k_0\end{pmatrix}\), \(L=\begin{pmatrix}0&1/2\\1/2&-1\end{pmatrix}\), \(N=\begin{pmatrix}0&1\\-1&0\end{pmatrix}\). The spin cross objective is \(\langle M,C\rangle\) because \(k(z)dG_{EB}=[k_0(1+u^2)+2k_1u]d\Sigma_{EB}\). For every \(\alpha,\eta\in\mathbb R\), use \(M'=M-\alpha L-\eta N\). Then
\[
 \langle M,C\rangle \le
 R(\alpha,\eta):=
 \sqrt{\operatorname{tr}(A_E M' A_B M'^\mathsf T)+2|\det M'|\sqrt{\det A_E\det A_B}}
 +|\alpha|r .
\]
This is duality of operator and nuclear norms plus the localizer. Symmetry gives \(\langle N,C\rangle=0\). The scalar formula follows by squaring the sum of the two singular values, so no matrix square roots or eigenvectors are needed in the certificate.

The infimum over the two real multipliers is exact for the diagonal-only closed midpoint relaxation. Apply the compact-convex minimax theorem to \(K\) in the norm unit ball and \((\alpha,\eta)\in\mathbb R^2\), with function \(\langle M',A_E^{1/2} K A_B^{1/2}\rangle+|\alpha|r\), affine in \(K\), continuous convex in the multipliers. The inner infimum discards exactly the asymmetric or localizer-infeasible \(C\), taking \(-\infty\) there and \(\langle M,C\rangle\) otherwise; the inner supremum is exactly \(R\). Attainment of the infimum is unnecessary; rational multipliers are dense and every rational choice is a certificate. The two branches combine independently only in the diagonal-midpoint relaxation. Actual nearest ordinary clock constraints can narrow the allowed diagonal \(H_Y\) and couple branches but cannot invalidate this upper bound.

Practical one-sided suite: certify native branch diagonal boxes and a lower bound for \(D\); get the initial \(H_Y\) intervals from WARD_HEAVY_NEAREST_CLOCK_CONES.md; fix independently rational \(\alpha_s,\eta_s\) and outward-bound \(R_s\) over those boxes (or over tighter common data). A strict \(\inf D>\sum_s\sup R_s\) proves native \(P<0\). Retain any directly certified signed cross terms separately. The determinant orientation is still a separate physical sign. Abstract relaxation exactness is neither physical realizability nor a score improvement.

For rank-one diagonal moments supported at different \(u_E,u_B\), take \(\alpha=0\) and
\[
 \eta=\frac{k_0(1+u_Eu_B)+k_1(u_E+u_B)}{u_B-u_E}.
\]
Then the witness gives \(R=0\) exactly: the Hankel contraction plus symmetry force the cross overlap to vanish. The same rational choice works with uncertain nearby data, where exact outward arithmetic reports the nonzero error rather than assuming purity.

Independent replay: 16,384 exact integer checks of the nuclear and localizing bounds on 8,192 positive atomic fixtures (both nondegenerate and rank deficient); no physical AP integral evaluated.
