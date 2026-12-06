# Inside-inside Hellinger of actual overlap PV ratio: finite pin cofactor return without a soft inverse

At two genuine fields on the admitted shell let \(M=D+W\), \(M'=D'+W'\) with \(D\) literal adjoint overlap and \(W,W'\succeq0\). Require the original Majorana charge convention \(M^T C=CM\), with unitary skew \(C\), and the original reality structure (closed under real affine combinations and rational functions) making the oriented Pfaffian real. Orient \(\operatorname{Pf}(CM)/\operatorname{Pf}(C)\) by positive real mass; neither endpoint need be invertible. Set
\[
 G=(M+\delta I)^{-1},\quad T=I-\delta G,\qquad
 G'=(M'+\delta I)^{-1},\quad T'=I-\delta G'
\]
at fixed hard \(\delta>0\). Since \(\operatorname{Re}D=D^\dagger D\), both M are accretive, and the only inverses here have norm ≤δ⁻¹. Direct multiplication gives
\[
  \operatorname{Re}T-T^\dagger T=\delta G^\dagger(\operatorname{Re}M)G\succeq0,
\]
as for \(T'\). In particular \(\|2T-I\|\le1\). The algebraic interpolation \(T_s=(1-s)T+sT'\) is firmly accretive, contractive, and preserves transpose/reality. No synthetic gauge field or law is used. Its interior kernel is exactly \(\ker T\cap\ker T'\), because \(\operatorname{Re}T_s\) bounds \((1-s)T^\dagger T+sT'^\dagger T'\). The normalized Pfaffian \(r_s=\operatorname{Pf}(CT_s)/\operatorname{Pf}(C)\) is nonnegative, by adding a positive shift then comparing to large real mass without zeros and taking a limit.

At endpoints this is exactly the original positive PV ratio \(r=p_W(M)/p_{W,\delta}(M)\): squares are equal from \(\det T=\det M/\det(M+\delta)\), signs from positive orientation, and equality extends to zero without dividing by \(p_W(M)\). Also \(0\le r\le1\). Define the polynomial Pfaffian adjugate \(\mathfrak A(Z)\) of even-dimensional skew Z by
\[
 \partial\operatorname{Pf}(Z)[E]=\tfrac12\operatorname{Tr}(\mathfrak A(Z)E).
\]
For invertible Z, \(\mathfrak A(Z)=\operatorname{Pf}(Z)Z^{-1}\), and the equality above is polynomial on singular Z. A skew-unitary congruence expresses its operator norm as the product of all the paired singular values except the smallest pair; this follows blockwise on canonical scalar skew planes and by continuity. Since \(CT_s\) is a contraction, the norm is ≤1 but the true polynomial will be kept below.

**Exact one-link return, no spectral gap for M.** The algebraic path yields
\[
 r'-r=\frac{\delta}{2\operatorname{Pf}(C)}
 \int_0^1\operatorname{Tr}\big[\mathfrak A(CT_s)\,C G\,(M'-M)\,G'\big]\,ds .
\]
For literal Wilson-sign kernels \(\mathcal H,\mathcal H'\) at the two true fields let \(R_t=(\mathcal H-it)^{-1}\), \(R_t'=(\mathcal H'-it)^{-1}\). The exact overlap link change is 
\[
 M'-M=W'-W-\frac{\gamma_5}{2\pi}\int_{\mathbb R} R_t(\mathcal H'-\mathcal H)R_t'\,dt
\]
in \(D=(I+\gamma_5\operatorname{sgn}\mathcal H)/2\). If \(P_\ell\) is the projector including all endpoint spin/color/affected source sites, then \(P_\ell(\mathcal H'-\mathcal H)P_\ell=\mathcal H'-\mathcal H\), and similarly for any local \(W\)-change (otherwise use its actual support/finite-rank decomposition). By cyclicity, the interaction in the sign term reads precisely the pin compression
\[
 P_\ell R_t' G' \mathfrak A(CT_s) C G\gamma_5 R_t P_\ell ,
\]
against the true \(\mathcal H'-\mathcal H\), and the W term reads \(P_\ell G'\mathfrak A(CT_s)CGP_\ell\) against \(W'-W\). This gives a finite-color trace norm bound, \(\mathcal L(U,U')\), for \(|r'-r|\) by integrating the trace norms of the displayed actual pin matrices with respectively \(\delta\|\mathcal H'-\mathcal H\|/(4\pi)\) and \(\delta\|W'-W\|/2\); \(|\operatorname{Pf}(C)|=1\). Both sign kernels have the actual collar gap for convergent resolvent products. No abs value is inserted before taking the exact signed cofactor trace if one uses the displayed exact identity. Replacing the pin matrices by operator norm bounds loses native smallness and is not claimed to suffice.

**Hellinger and anchor normalization.** Pairwise,
\[
 |\sqrt r-\sqrt{r'}|^2
 \le \min\{\mathcal L,\mathcal L^2/(r+r')\}
\]
with zero on the \(r=r'=0\) branch. Thus one can use a zero-safe clipped absolute or relative pressure. Let \(a=\operatorname{Tr}W_-\) at the actual field and \(a'\) similarly. Exactly,
\[
 |\sqrt{ar}-\sqrt{a'r'}|^2
 \le 2\min(a,a')\min\{\mathcal L,\mathcal L^2/(r+r')\}
       +2\max(r,r')|\sqrt a-\sqrt{a'}|^2 .
\]
This is the triangle inequality expanding at the endpoint with smaller anchor coefficient. If \(a=\|J_-\|_{\rm HS}^2\), the last square is bounded by the literal \(\|J_-' -J_-\|_{\rm HS}^2\), including zero at either endpoint. The sign kernel and literal source derivative have not been interchanged.

When the actual absorbed hard factor approximates the positive regularized Pfaffian with \(|\log(p_{W,\delta}/F_{\rm hard})|\le e\) on the shell, its exact residual is \(ar\,e^{\epsilon(U)}\) with \(|\epsilon|\le e\). On inside-inside pairs the normalized Hellinger bound for \(ar\) then carries over up to \(O(e^{O(e)}e^2)\) plus a factor \(O(e^{O(e)})\), by expanding the square-root difference and using stationarity of the reference endpoint pair; normalization \(Z_{\rm res}\) and the mark \(ar\) are comparable by \(e^{\pm e}\). Keep hard approximation outside the shell out of this step. The outstanding quantitative statement is the **actual** normalized inside-inside expectation of the cofactor-return and anchor terms at the log-shifted \((\log N)^{-3}\) pressure scale. The exact reduction neither assumes a uniform massless inverse nor asserts that pressure merely from the hard gap.
