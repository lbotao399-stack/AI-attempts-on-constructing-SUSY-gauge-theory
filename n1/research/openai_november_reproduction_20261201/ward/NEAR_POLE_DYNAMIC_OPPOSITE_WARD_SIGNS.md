# Dynamic near-pole fields give opposite signed Ward numerators at the same mass

Keep the original signed AP Wilson–Majorana regulator, all four clover leaves and the original two readouts at \(t=N/3\), \(\beta_N=4\log N\). Fix the same prescribed \(m=-x=-b/\beta_N\) for any fixed \(b>0\), in particular the pole coefficient. The input is the extended static magnetic construction in near_pole_static_magnetic_obstruction.md. The construction below turns on an actual temporal gauge link, hence nonzero electric curvature, without changing the mass or the Ward marks. It gives real opposite signs for the fixed-history numerator and for two open restricted signed integrals; it does not estimate the *uncut* bracket.

## 1. The complete actual electrodynamic source

Use the same anisotropic \(U_1,U_2\) and pole equation
\[
 M_3+d_2^2/M_1+d_1^2/M_2=0,
 \quad (M_1,M_2,M_3)=(-x+a_2,-x+a_1,-x+a_1+a_2).
\]
Set \(d_3=\sin(2\theta_3)=\alpha/N\) in the third spatial link for any fixed \(\alpha>0\). Now replace the trivial temporal link by \(U_0=\exp(-i\theta_0\sigma_3)\), \(d_0=\sin(2\theta_0)=\omega/N\). This is a family of periodic links with true nonzero \(01,02\) plaquettes; fixing temporal gauge rotates the spatial links in time. The old full static AP inverse has norm \(O(N)\) uniformly in every spatial momentum. The temporal change has full operator norm \(O(|\omega|/N)\), so choosing a small cutoff-independent \(|\omega|\) preserves the inverse and the original positive Pfaffian. No claim of reflection positivity conditioned on these dynamic fields is needed.

Under the prior color-spin transformation \(S=\operatorname{diag}(\gamma_1,\gamma_2,\gamma_3)\), put \(G=\gamma_1\gamma_2\gamma_3\), \(F=\gamma_1\gamma_2\), \(\Gamma=\gamma_0\). The two Clifford matrices \(F\) and \(\Gamma G\) commute, with \(F^2=-1\), \((\Gamma G)^2=1\). The static spatial zero-mode isometry is
\[
 Q u=L^{-1/2}(-b_1G u,-b_2G u,u),\quad
 b_1=d_2/M_1,\ b_2=d_1/M_2,\quad L=1+b_1^2+b_2^2.
\]
Let \(A_B\) be the complete transformed magnetic row and \(A_T\) the complete transformed \(T_0=\Gamma\chi^E\) row. The additional magnetic leaves cost \(O(d_3\sqrt x)\). The exact electric quaternion clover components, up to the same universal nonzero color convention as for the magnetic coefficient, are \(F_{01}=(d_0d_1/2)e_2\), \(F_{02}=-(d_0d_2/2)e_1\), \(F_{03}=0\). Thus the leading and complete electric identities are
\[
 A_BQ=\frac{d_1d_2}{2\sqrt L}G+O(d_3\sqrt x),\quad
 A_T=\frac{d_0}{2}F(d_2,d_1,0),\quad
 A_TQ=\frac{d_0 M_3}{2\sqrt L}FG .
\]
In the last equality the leading apparently larger soft electric overlap cancels by the exact pole equation; the remaining \(M_3\) is **nonzero**. Put \(B_*=d_1^2d_2^2/(4L)\asymp x^3\) and \(h=d_0 M_3/(d_1d_2)\sim (5\sqrt3/12)d_0\), preserving a common color normalization if it is not one. Therefore the current-to-electric mixing operator on the old soft spinor is asymptotically \(h F\), at a nonzero scale \(O(1/N)\).

## 2. The exact AP Schur limit and profiles

Write the temporal Laurent symbol before color-spin transformation as
\[
 I-\tfrac12(zR_0+z^{-1}R_0^T)
       +\tfrac12\Gamma(zR_0-z^{-1}R_0^T),
\]
where \(R_0=\operatorname{Ad}U_0\). At \(z=1+\zeta/N\), the new order-\(1/N\) temporal term in \(B(z)=\Gamma D'(z)\) is \(-d_0 S J_3 S= d_0 F K_3\), with \((K_3)_{12}=(K_3)_{21}=1\). All remaining perturbative temporal pieces uniform on bounded \(\zeta\) cost \(O(N^{-2})\). Using \(Q^\dagger F K_3Q=2b_1b_2 F/L=-k_xF\), \(k_x\to\sqrt3/2\), together with the spatial compression for \(U_3\), the low Schur matrix is
\[
 N B_{\rm eff}(z)= k_x(\alpha\Gamma G-\omega F)-\zeta I
                  +O(N^{-1}x^{-1/2}).
\]
The two outer matrices remain the actual marked matrices. Their hard-block corrections after Schur are relative \(o(1)\) at **their respective scales**: for \(A_BQ\asymp x^{3/2}\) the error is \(O(\sqrt x/N)\), and for \(A_TQ\asymp |d_0|x^{3/2}\) it is \(O(|d_0|/N)\) because \(\|A_T\|=O(|d_0|\sqrt x)\). In the low resolvent the complete ordinary row \(A_X=A_B+\Gamma A_T\) can consequently be replaced by \(A_B\) in the leading coefficient, including in the mixed row with one electric mark. The hard direct term is negligible at these scales; for instance it is \(O(|d_0|x)\) against \(NB_*|h|\asymp x^3\) in the mixed case. Every omitted term here tends to zero after dividing by the indicated scale for fixed nonzero \(\omega\), because \(Nx^k\to\infty\) for any fixed k.

Set \(q=\alpha\sqrt3/2\), \(r=\omega\sqrt3/2\). The four scaled poles are indexed by \(\epsilon,v=\pm1\) and converge to \(z_{\epsilon v}=\epsilon q-i v r\). These are the joint eigenvalues of \(q\Gamma G-rF\) on its four distinct one-dimensional eigenspaces for \(q,r\ne0\). The hard annular inverse bound from the static proof is unaffected: \(O(1/N)\) changes preserve \(O(x^{-6})\) on the two radii \(1\pm c\sqrt x\), and the total annular pole count is four. The exact AP roots \(z^N=-1\) give the same contour coefficient kernel \(z^{t-1}/(1+z^N)\); the two boundary integrals are exponentially small in \(N\sqrt x\). Choose small fixed \(|r|<\pi/4\) so all soft contours avoid the AP limiting poles of the residue kernel. Both image arcs are retained; on the soft contours their combined factor is
\[
 \varphi_s(\zeta)=\frac{e^{s\zeta}}{1+e^\zeta},\quad
 s=t/N=1/3,\qquad
 f_s(\zeta)=\zeta\varphi_s(\zeta).
\]
The multiplier \(f_s\) is for the scaled actual centered difference \(N\partial_0^c\), not an approximation away from the low contours.

Because the magnetic spin row commutes with physical \(\Gamma\), in this frame its reverse Dirac contraction is \(-A_B B(z)^{-1}A_B^\dagger\Gamma\) at leading order. The joint spin projectors have trace against \(\Gamma\) zero (conjugation exchanges the eigenvalue sign of \(\Gamma G\)) and trace against \(F\) equal to \(iv\). The Bessel or positive-mass approximation is not used here. With the actual original two trace readers, this gives
\[
 \frac{c_2}{B_*}\to\sum_{\epsilon,v}\varphi_s(z_{\epsilon v}),
 \qquad \frac{N D c_2}{B_*}\to\sum_{\epsilon,v} f_s(z_{\epsilon v}),
 \qquad \frac{c_1}{B_*},\ \frac{N D c_1}{B_*}\to0,
\]
and
\[
 \frac{N\tau_2}{B_*h}\to\sum_{\epsilon,v}iv\, f_s(z_{\epsilon v}),
 \qquad \frac{N\tau_1}{B_*h}\to0 .
\]
The sign of the mixed coefficient comes from the original contour: \(B_{\rm eff}^{-1}\) has negative soft residue and the ordinary reader contributes a minus sign. For a common positive normalization of both source rows all these formulas acquire the same positive constant.

## 3. Actual opposite numerator signs and strictly bounded restricted integrals

For \(r=0\), with \(H(q)=\cosh(q/6)/\cosh(q/2)\), the displayed \(c_2\) coefficient is \(2H(q)>0\), and the \(NDc_2\) coefficient is strictly negative. Both strict facts persist for small fixed \(|r|\). The leading mixed scalar for \(r\downarrow0\) is real and has expansion
\[
 \sum_{\epsilon,v}iv\, f_s(\epsilon q-i v r)
   =2r\,[f_s'(q)+f_s'(-q)]+O(r^3)
   =2r\,[H(q)+qH'(q)]+O(r^3).
\]
After factoring positive \(H(q)\), its linear coefficient has sign
\[
 1+q\left[\tfrac16\tanh(q/6)-\tfrac12\tanh(q/2)\right].
\]
It is strictly positive at \(q=1\) and strictly negative at \(q=8\). Use one sufficiently small fixed \(\omega>0\) for both. Since \(h>0\), \(d_1^{\rm Ward}=Dc_2<0\), and all other first-order spin terms vanish as displayed, the **original fixed-history** numerator
\(p(U)=\tau_1Dc_1-\tau_2Dc_2\)
has opposite signs for these two actual dynamic families at the same prescribed mass, with \(|p(U)|\asymp x^6/N^3\). Their fixed-history \(W(U)\asymp x^6/N\), but \(\delta(U)=o(x^6/N^2)\) at this leading approximation; it is not a determinant guard. Replacing \(\omega\) by \(-\omega\) reverses both \(h\) and the odd-in-r response, **not** their leading product. Thus time-profile reversal alone does not cancel the local numerator sign; the exact gauge actions of the two reversed histories coincide.

There are also actual restricted Haar integrals with the indicated signs and two independent histories. Around each of these \(q=1,8\) centers take a link sup-norm ball of radius \(\varepsilon_N=c x^2/N^3\) with c sufficiently small. The full original inverse is \(O(N)\) throughout, Pfaffian stays positive, ordinary rows change by \(O(x^2N^2\varepsilon_N)\), and complete electric derivative rows change by \(O(xN\varepsilon_N)\). The latter uses the original electric mark norm \(O(\sqrt x/N)\), the clover derivative \(O(\varepsilon_N)\), and both actual time orientations. These differences are smaller than their relevant strict scales \(x^3/N\) and \(x^3/N^2\), respectively. Normalize every row separately within the ball by its own positive gauge-weighted Pfaffian integral; then integrate the two histories independently before forming \(p=\det(\tau,d)\). The component inequalities are uniform, so each restricted determinant keeps the sign just proved. Dividing individual unnormalized restricted rows by the **original** \(Z_N\) instead multiplies the restricted product by the square of a positive factor and likewise preserves it. This is not an integral of the pointwise product.

Their original normalized total weights are negligible (same product Haar estimate as the static note, with the true signed partition lower). Both signs can occur for distinct actual fluctuating histories of positive measure even with identical mass and with no Pfaffian sign change; determining which orbit of fluctuations wins under the full thermal measure remains indispensable. No uncut sign, simultaneous determinant guard, mass bracket or score follows.
