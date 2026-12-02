# All fixed moments of the spatially averaged kinetic log in the propagated current

Use the actual full coherent current, source adjoint and arc lengths of [PR #292, eqs. (8)–(18)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md), on its stated compact negative-mass interval, \(\beta\ge1\), \(3\mid N,\ N\ge36\). Let \(V=N^3\), \(E=3V\) and \(S=\sum_e-\log(K_e/\lambda_0)\) be the commuting kinetic log in the kinetic-centered transfer representation. Write \(\widehat T=T/\|T\|_{\rm kin}\). In this representation \(T=K^{1/2} A K^{1/2}\), with the complete matter multiplier bounded by \(e^{18V}(m+7)^{6V}vI\le e^{18V}(m+7)^{6V}I\), as used in the cited potential-centered bound. Its eqs. (15)–(16) then give
\[
 \widehat T\preceq e^C e^{-S},\quad
 C=V[39/2+6\log(m+7)+3\log1536+(9/2)\log\beta].
\]
All transfer powers and sources below are transported to this same representation by the common polar equivalence. If compressed physically, \(S\), its spectral projections and \(K\) preserve Gauss, and the order remains valid.

Let \(J_a\) be the complete coherent current, \(a_0=t-2,\ b_0=N-t-2,\ t=N/3\), and \(Z(a,b)=\sum_j\|\widehat T^{a/2}J_j\widehat T^{b/2}\|_2^2\). The two inverse-form expectations relative to \(Z(0,0)\) are both bounded by \(R=\exp[V(2240+64\log\beta)]\) by the cited complete adjoint estimate. In the joint left/right spectral measure with nonnegative weights \(|J_j|^2/Z(0,0)\), each first moment of \(-\log\widehat T\) is at most \(\log R\) by Jensen applied to the inverse moment. Another Jensen application gives \(Z(a,b)\ge Z(0,0)R^{-(a+b)}\) for \(a,b\ge0\). Log-convexity in \(a\) at fixed \(b\) gives
\[
 \frac{Z(a_0-1,b_0)}{Z(a_0,b_0)}
 \le \left[\frac{Z(0,b_0)}{Z(a_0,b_0)}\right]^{1/a_0}
 \le R^{(a_0+b_0)/a_0}\le R^{16/5},
\]
since \(Z(0,b)\le Z(0,0)\). The same bound holds for the other arc.

Set \(P_s=1_{\{S\ge s\}}\). The comparison gives \(\|P_s\widehat T^{1/2}\|^2=\|P_s\widehat T P_s\|\le e^{C-s}\), using a bounded operator inequality and no claimed joint order between \(\widehat T\) and \(S\). Remove one transfer half-step from the actual propagated left column by applying this estimate; division is by exactly its own complete squared norm \(Z(a_0,b_0)\). Consequently under that normalized actual current state,
\[
 \Pr(S\ge s)\le \min(1,e^{C+(16/5)\log R-s}).
\]
The same holds on the right. In particular at fixed integer \(p\ge1\), \((\mathbb E S^p)^{1/p}\le C+(16/5)\log R+(p!)^{1/p}\) by domination by the nonnegative shift plus a unit exponential. It follows that \(S/E\) has all fixed moments of scale \(O(\log(2+\beta))\).

If the \(p\) links are sampled independently and uniformly, their symmetric product average of the individual kinetic logs is exactly \((S/E)^p\); for uniform distinct links it is bounded above by \(E^p/(E)_p\) times this. This is not a bound for the four specific neighboring links of a plaquette, or an ordered word on a changed coherent source. Translation and rotation invariance and Gauss alone do not bridge the gap. For example, put normalized spin-network characters of a single plaquette into an equal incoherent mixture over its locations/orientations. They are gauge invariant and are joint kinetic-log eigenvectors supported on the four edges of that plaquette with a common spin. With that common log on the order of \(V\log\beta\), the first individual means remain \(O(\log\beta)\) but two specified edges on a plaquette have product mean at least the squared log divided by \(3V\). This is a kinematic fixture, not the actual propagated current. No physical endpoint sign or score credit follows.
