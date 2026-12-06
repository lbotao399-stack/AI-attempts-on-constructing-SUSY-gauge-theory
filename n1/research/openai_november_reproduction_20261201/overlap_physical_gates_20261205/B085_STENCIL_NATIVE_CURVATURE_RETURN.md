# Four-mass native half-shell: exact curvature-only Sylvester return

Fix one original AP gauge history and its normalized nonnegative raw anchor weight \(d\nu=1_{\mathcal E}p_W\,d\mu_g/Z_0\). Write \(A=D^\dagger D\) for the literal adjoint overlap operator, \(L\) for the AP covariant graph Laplacian, and \(U=W_{\rm geo}/14\) for the actual nonnegative geometric potential in \(L\preceq14(A+U)\). The physical anchor is \(B=W_-^{1/2}\), with \(W_-=J_-^2\) site diagonal. All expressions here act on that history; no sea change. Let \(\Pi=1_{(0,v]}(A)\), \(h=28v\), \(H=1_{[h,\infty)}(L)\), and \(f=f_h(L)\) for any smooth nondecreasing real function \(f_h\) equal to zero below \(h\) and one above \(2h\). On \(\mathrm{ran}H\) set
\[
 K_H=H(A+U)H,\qquad K_H\succeq L_H/14\succeq 2v.
\]
If \(H=0\), every high term below is zero. Let \(X=\Pi fH\) with this high domain and low \(A\) range. Direct multiplication gives the exact equation
\[
 XK_H-A_\Pi X=C,\quad
 C=\Pi[f,A]H+\Pi fHUH,\quad A_\Pi=\Pi A\Pi.
\]
Indeed \(fH=Hf=f\), and the two \(A\) terms differ by \(\Pi(fA-Af)H\). This replaces the mismatch \(L-14A\) by a literal smooth-cutoff curvature commutator and a positive-form potential insertion. Neither term needs a sign estimate, and both vanish in commuting flat geometry when \(U=0\). No exact overlap null slot enters.

Put
\[
 \mathscr C_v=\int\sum_{n\ge0}2^{-n}
 \left\|C K_H^{-1}(2vK_H^{-1})^n HB\right\|_{\mathrm{HS}}^2\,d\nu .
\]
Then
\[
 \Pi fB=\sum_{n\ge0}2^{-n}(A_\Pi/v)^n C K_H^{-1}(2vK_H^{-1})^n HB,\qquad
 \int\|\Pi fB\|_{\mathrm{HS}}^2d\nu\le2\mathscr C_v.
\]
The exact tail after \(K\) terms is \(A_\Pi^K X K_H^{-K}HB\), bounded by \(2^{-K}\|HB\|_{\rm HS}\) on each history. The low complementary reader \(\|(1-f)B\|^2_{\rm HS}\) is at most \(C(v^2+V^{-1})\operatorname{Tr}W_-\): use \((1-f)^2\preceq1_{[0,2h]}(L)\), periodized four-dimensional walk heat diagonal, and take unit norms of all path transports including the AP seam. Keep the latter finite-volume term unless the actual low reader is controlled. For \(r>0\) the original order-three stencil \(\Delta_{3,u}\) satisfies \(0\le\Delta_{3,u}(r)\le C\min(r/u,(u/r)^3)\) and vanishes at exact zero. Applying the preceding bound on upper dyadic intervals, with \(\mathscr W=\int \operatorname{Tr}W_-d\nu\), gives
\[
 \mu(\Delta_{3,u})\le C(u^2+V^{-1})\mathscr W+
   C\sum_{j\ge0;\,2^{j-1}u<1}2^{-3j}\mathscr C_{2^ju}.
\]
This treats the original positive four-mass estimate, including its exact contact subtraction, with the complete original fine sink. To read the return terms as actual source columns: \(HB\) is the projected anchor, \(K_H^{-1}(2vK_H^{-1})^nHB\) its comparator-propagated column, and the displayed \(C\) inserts the *literal* curvature commutator and potential on this same column before projecting onto the actual low overlap space. These are auxiliary estimating readers, not interchangeable probe species or a replacement gauge law.

**Resolving the commutator down to native plaquette insertions.** For a finite spectral decomposition \(L=\sum_i\ell_iE_i\), the exact identity is
\[
 [f_h(L),A]=\sum_{i,j} f_h^{[1]}(\ell_i,\ell_j)\,E_i[L,A]E_j .
\]
Equal-eigenvalue blocks on the right vanish. Use the literal Wilson-sign kernel \(\mathcal H\) defining the overlap, \(\mathcal V=\gamma_5\operatorname{sgn}\mathcal H\), and \(A=(2+\mathcal V+\mathcal V^\dagger)/4\) in the \(D=(1+\mathcal V)/2\) convention (switch the corresponding overall sign if the repository defines \(\mathcal V\) with a minus sign). Since \(L\) commutes with \(\gamma_5\),
\[
 [L,\operatorname{sgn}\mathcal H]=-\frac1{\pi}\int_{\mathbb R}(\mathcal H-it)^{-1}[L,\mathcal H](\mathcal H-it)^{-1}\,dt .
\]
The sign is fixed by \([L,R_t]=-R_t[L,\mathcal H]R_t\). The gapped resolvent integral converges in norm, with upper bound \(\|[L,\mathcal H]\|/\mathrm{gap}(\mathcal H)\). Each term of \([L,\mathcal H]\) is a fixed spin coefficient times \([T_\mu^\epsilon,T_\rho^\kappa]\), since both kernels are finite linear combinations of covariant shifts and onsite terms. Each nonzero distinct-direction commutator equals the oriented plaquette minus identity times an ordered unitary two-link transport, with actual seam signs retained; same-axis signed shifts commute. This identifies the source-resolved return without replacing it by sup-curvature. The divided-difference representation is exact but a scalar maximum of its coefficients alone is not an operator norm bound.

**A sufficient weighted condition.** Fix \(0<\delta\le1/2\). If \(\|CK_H^{-1+\delta}\|\le c_*v\) on a collection of actual histories, then on that collection \(\mathscr C_v\le C_\delta c_*^2(v^2+V^{-1})\mathscr W\). Indeed \(K_H^{-2\delta}\preceq14^{2\delta}L_H^{-2\delta}\) by operator monotonicity in this power range, and by the same local heat estimate \(\|L_H^{-\delta}HB\|^2_{\mathrm{HS}}\le C_\delta(1+V^{-1}h^{-2\delta})\operatorname{Tr}W_-\). The condition is optional; a direct bound on \(\mathscr C_v\) on the original weighted law is weaker. Neither condition for rough gauge fields is proved here. Pointwise comparison at finite volume gives an \(O(u^2+V^{-1})\) scale only, even if the entire curvature term is controlled, unless an extra estimate removes the local finite-volume floor.
