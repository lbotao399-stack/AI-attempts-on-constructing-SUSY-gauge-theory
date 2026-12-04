# Native Ward signs on the entire coupled eight-link conditional

Keep \(N=36,m=-1/2,\beta=4\log36\), the original AP Wilson–Majorana regulator, all native clover source pairs at lags 11–13, and the original two independent history ordering. Let \(A\) be the two direction-one links on the same spatial bond at \((x,y,z)=(0,0,0)\), \(t=0,11\). Allow also the entire six-link direction-one exterior strip \(E\) at \((0,18,18)\) and \(t=3,\ldots,8\). All other links remain frozen identity. No condition is imposed on the eight variable quaternions. In particular the genuine conditional law of \(E\) includes each nearest temporal coupling \(\exp[\beta\operatorname{ReTr}(q_tq_{t+1}^{-1})/2]\) and the actual exterior staples; it need not and must not factor across these six links. No plaquette meets \(A\) and \(E\), so the full two-link \(A\)-law from the prior calculation is the correct conditional at **every** value of \(E\).

The changed plaquettes supply temporal source support for \(E\) only at \(t=2,\ldots,9\). For \(A\) the support is \(\{35,0,1,10,11,12\}\). On the periodic geometry, no ordered pair at lag 11, 12 or 13 with both ends in their union uses an \(E\) clock. Thus no original source pair is added or altered. The paths inside the native fermionic propagator do of course see \(E\); all effects of that change, including the Pfaffian multiplier, are bounded below without replacing the AP law.

## Aggregate Schur comparison

Let \(G\) be the fixed-flat AP Wilson inverse, \(T_U=G_{UU}\), \(U=A,E\), and \(V_U\) the original adjoint hopping change on the selected endpoints. The endpoint links are disjoint; in each selected spin irrep the two directions have rank-one spin projectors and \(\|\operatorname{Ad}q-I\|\le2\). Consequently \(\|V_U\|\le2\) and \(\operatorname{rank}V_U\le4\) per link in that irrep. We retain the actual color factor of three. Orient selected determinants from the flat sea, using the identical conjugate spin blocks in the original determinant and its Pfaffian square root as in the full two-link calculation. The elementary estimates \(\|T_A\|\le.318\) and \(0<\det K_A<1.01\) follow from the previous isolated-pulse formula and a \(10^{-4}\) off-clock operator norm; the replay revalidates the constants. Write \(K_A=I+T_AV_A\), \(K_E=I+T_EV_E\). The new directional enclosures give
\[
 \|T_E\|<.354,\qquad
 C_{AE}:=\|G_{AE}\|_{F,\mathrm{spin}}<5.170\cdot10^{-11},\quad
 C_{EA}<5.170\cdot10^{-11}.
\]
The crossing Frobenius norm is for the spin-only matrix because the free Green kernel is color-diagonal. Each is also an operator-norm upper bound when tensoring by \(I_3\). The selected exterior norm uses the square root of the maximum absolute row sum of the **signed** Gram \(T_E^T T_E\), not the absolute row sum of \(T_E\). The crossings use the exact antipodal Fourier multiplier \((-1)^{n_y+n_z}\) in the full AP sum. Odd transverse sine terms vanish at this displacement; even transverse clover terms are retained. The original left/right summed sources are evaluated in the same native case and spin list; all occupied pairs, including multiple same-type pairs at one lag, are counted.

Set \(w_A=2/(1-2\|T_A\|)\), \(d=C_{EA}w_A C_{AE}\), and \(w_E=2/[1-2(\|T_E\|+d)]\). These bound the resummed factors \(V_U(I+G_{UU}V_U)^{-1}\) (for \(E\), after dressing \(A\)). In particular every inverse exists at every gauge value, and the isolated oriented sea \(p(E)=p(\mathrm{flat})\det K_E\) is positive by continuity and the norm bound. For a case with actual spin norm bounds \(l_A,r_A,l_E,r_E\) for its left/right source-to-endpoint rows (with the respective source-color vector magnitudes extracted), the propagated change has norm bound
\[
 \Delta_G\le w_E(l_E+l_A w_A C_{AE})(r_E+C_{EA}w_A r_A).
\]
The reference dressed propagator bound is \(G_0^*=10^{-3}+l_Aw_A r_A\) in the same color-factored units. These are obtained by Schur dressing the original propagator through \(A\), then \(E\), rather than by dropping mixed native links or reorienting the Pfaffian.

The full marked Pfaffian divided by the positive exterior sea contains \(\det K_A\) times the exterior determinant ratio \(1+\Delta_{\det}=\det(I+M)\), where \(M=-K_E^{-1}G_{EA}V_AK_A^{-1}G_{AE}V_E\), up to the harmless switch of the two product orders inside a determinant. A trace-norm estimate gives
\[
 \|M\|_1\le \rho=\frac{3\cdot2d}{1-2\|T_E\|}, \qquad
 |\Delta_{\det}|\le e^\rho-1\le \frac{\rho}{1-\rho}.
\]
The factor \(3\) is from the product of the two \(\sqrt3\) color factors in the Frobenius norms. This bound follows from Schatten Hölder with the two crossing legs Hilbert–Schmidt, and \(|\det(I+M)-1|\le\prod_i(1+s_i(M))-1\) by the exterior-power determinant expansion. It replaces a much worse rank-times-op-only error. Positivity is retained by the original Schur and orientation, not by taking an absolute Pfaffian.

Use the exact two-link Wilson mean \(\mathbb E_A[r_0r_{11}]\le \mathbb E_A r^2=.0342753\ldots\), where \(r^2\) is the imaginary quaternion radius squared. For the case in question the mean perturbation is bounded, in units of \(p(E)\), by
\[
 \frac{1.01\,\mathbb E_A r^2}{8\cdot36^4}
 \left[(1+\eta)\Delta_G+\eta G_0^*\right],\qquad
 \eta=\rho/(1-\rho).
\]
The historical factor is the original clover and all-origin normalization. Compute the six error bounds case by case, including the center and all \(EE,EB,BE,BB\) inputs with the exact original half-difference coefficients. Their maxima are below \(7\cdot10^{-28}\) in the \(p(E)\)-divided mean. Use the exact prior 20-positive-node benchmark, not a low-radius expansion or approximated new stencil.

## Ordered signs and scope

Uniformly for **each pair** \(E,E'\) of exterior strip values, putting each mean into the original ordered, spin-resolved Ward bilinear yields
\[
 P/[p(E)p(E')]< -10^{-50},\qquad
 \widehat\delta/[p(E)p(E')]> 10^{-50}.
\]
The outward replay gives upper \(P<-1.0134\cdot10^{-50}\) and lower \(\widehat\delta>1.0607\cdot10^{-50}\) in these units. This uses \(P=2(\tau_-s_+-\tau_+s_-)\) and \(\widehat\delta=-2(c_+\tau_-+c_-\tau_+)\) on their correct independent slots; it is not a same-history quadratic average. Since \(p(E)/p(\mathrm{flat})>.29^{24}\), even in common \(p(\mathrm{flat})^2\) units the margins are at least \(10^{-50}\cdot .29^{48}>0\). Here the determinant lower bound uses that the nontrivial eigenvalues of \(I+T_EV_E\) move from one by at most \(2\|T_E\|\), with at most 24 nontrivial eigenvalues counted algebraically. Integrating \(E,E'\) under two independent copies of the actual **coupled** normalized Wilson law preserves both signs, no angular quadrature or strip factorization needed.

The companion replay combines the immutable selected AP stencil and positive 20-node reference with the extended directed antipodal Fourier calculation, ordered support audit, signed Gram norm, exact radial moment, per-case Schur and determinant estimates. The \(10^{72}\) outward interval representation is unchanged. This establishes the complete specified eight-link conditional. It does not control generic frozen exteriors, the ambient Haar/Pfaffian ensemble, a cutoff-uniform negative endpoint, or any score gate.
