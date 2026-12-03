# Noncollinearity enters at the same order as the Cartan Pfaffian coupling

For the [two separated active links](WARD_REMOTE_TWO_LINK_NEUTRAL_PROPAGATION.md), now let their small quaternion vectors \(a,b\) have independent uniform directions. In the real color generators \(J(a)w=a\times w\), write \(\operatorname{Ad}q_a=I+2J(a)+2J(a)^2+O(|a|^3)\); each first Wilson defect has spin-spatial operator \(X_a\) times \(J(a)\), with the convention factor absorbed into \(X_a\). Contract the exact clover vectors \(a,b\) against the propagator. A one-link linear or same-link quadratic correction is killed by \(J(a)a=0\) or \(b^\top J(b)=0\). Of the two mixed propagator orders one gives
\[
 b^\top J(a)J(b)a=|a|^2|b|^2-(a\cdot b)^2,
\]
and the other gives zero. The flat propagator has a color factor \(a\cdot b\); multiplying by the mixed quadratic charged-Pfaffian term introduces \((a\cdot b)^2\). At fixed radii, full angular averaging gives factors \(1/3\) and \(2/3\) multiplying \(|a|^2|b|^2\) for these two contributions. Verified on 36 exact octahedral axis pairs, which integrate the second moments exactly. Independent even radial Wilson gauge factors do not suppress the mixed propagator contribution. The noncollinear spin-spatial coefficient in the original localized geometry remains to be evaluated.

The expansion has a constructive radius and remainder even at the heavy negative bare mass. For full free coordinates \(v_\mu=1-\cos p_\mu\), \(w=\sum_\mu v_\mu\), one has
\[
 D_0^\dagger D_0=(w-\tfrac12)^2+\sum_\mu \sin^2p_\mu
 =\tfrac14+w+w^2-\sum_\mu v_\mu^2\ge\tfrac14
\]
in every AP mode. The gap identity was independently checked in 2,197 exact rational fixtures. Extend the quaternion vectors to \(a=z_1 n_1,\ b=z_2 n_2\) at fixed real unit axes and choose the same analytic branch \(q_0=\sqrt{1-z_i^2}\) near zero. On the polydisc \(|z_i|\le\rho=1/8\), each projected off-diagonal link change has norm at most \(2\rho\sqrt{1+\rho^2}+2\rho^2<3/10\). The link supports are disjoint in time, so the maximum bound suffices for the two together. Thus \(\|G_0\Delta D\|<3/5\), the resolvent norm is at most \(5\), and the flat-normalized analytic Pfaffian ratio is bounded by \((8/5)^{24}\) even allowing rank 48 for the link defect. Use the square root of the finite-rank relative determinant continued from one, not a fluctuating inverse Pfaffian. For the two source factors linear in \(z_1,z_2\), the angular-averaged undivided mark on this polydisc is bounded by \(M=5 C\rho^2(8/5)^{24}\) for the fixed finite source norm product \(C\).

Symmetric directional averaging kills odd powers of each complex scale separately, and a zero radius annihilates the associated clover. By Cauchy, after subtracting the degree-\((2,2)\) term the remaining absolute error at real radii \(r_i<\rho\) is at most
\[
 M u_1^2u_2^2\left[\frac1{(1-u_1^2)(1-u_2^2)}-1\right],\qquad u_i=r_i/\rho.
\]
Thus a genuine nonzero sign of the combined leading coefficient, if calculated, would persist on all sufficiently small two-link radial balls. The Cartan result pays only its first angular term; no sign for the full Ward source follows.
