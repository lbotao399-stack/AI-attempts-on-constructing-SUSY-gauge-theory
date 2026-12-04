# Six native Ward readings: reflected three-clock interpolation

Keep the original heavy endpoint, running Wilson coupling, \(j=N/3-1\), and \(a=j+2h\) with \(h\ge2\). Let \(b=N-j\) and assume \(a<b-2\). The measured norms are the same six as in [the two-clock certificate](WARD_HEAVY_SIX_DIAGONAL_CLOCK_SELECTION.md): early major \(A_\sigma=D_\sigma(j)>0\), early minor \(U_\sigma(j)\), and late major \(D_\sigma(a)\) for both spins. This refinement uses the relative scale of the two already measured \(A_\sigma\)'s. It does not require lower bounds on either late norm.

Define \(s_\sigma\ge[D_\sigma(a)/A_\sigma]^{1/h}\), \(r_\sigma^2\ge U_\sigma(j)/A_\sigma\), and \(L_\sigma\ge D_{-\sigma}(a)/A_\sigma\). Put \(\theta=2/(b-a)\in(0,1)\). The same original positive two-arc transfer and native opposite-spin adjunction give
\[
 U_\sigma(j+2)=D_{-\sigma}(b-2)
 \le D_{-\sigma}(a)^\theta D_{-\sigma}(b)^{1-\theta}
 = D_{-\sigma}(a)^\theta U_\sigma(j)^{1-\theta}.
\]
Here \(b-2=\theta a+(1-\theta)b\) and the inequality is log convexity of the full thermal norm. The early minority is precisely the third sample of the *opposite* major spectral curve. No thermal arc is dropped. At vanishing minority the statement follows by positivity of the spectral representation at the interior clock.

Let \(v=U_\sigma(j)/A_\sigma\), \(u=\langle d,Xd\rangle\), where \(d\) is the normalized dominant vector at the early clock and \(X\) the two-step multiplier as in the earlier test. Jensen gives \(0\le u\le\|Xd\|\le s_\sigma\). The normalized difference of the full norms \(x_\sigma\) is bounded below by
\[
 1-u-2\sqrt{v}\sqrt{1+s_\sigma^2-2u}+v-L_\sigma^\theta v^{1-\theta}.
\]
The cross term uses Cauchy on \((1-X)d\) paired with the early minority. For \(D=1-s_\sigma>0\), set \(z=\sqrt{1+s_\sigma^2-2u}\ge D\) and minimize \((1-s_\sigma^2)/2+z^2/2-2\sqrt{v}\,z\) over \(z\ge D\). The result is \(F_D(v)=D(1-2\sqrt v)-(2\sqrt v-D)_+^2/2\). The function \(F_D(v)+v\) decreases on the full nonnegative axis: first its derivative is \(1-D/\sqrt v\le-1\) for \(0<\sqrt v\le D/2\); afterwards the derivative is \(-1\). Consequently strict positivity of
\[
 X_\sigma=F_{1-s_\sigma}(r_\sigma^2)+r_\sigma^2-L_\sigma^\theta(r_\sigma^2)^{1-\theta},
 \qquad
 Y_\sigma=1-s_\sigma-r_\sigma^2
\]
suffices in each spin. As before \(y_\sigma\ge Y_\sigma\) because the late minority is nonnegative, and the original negative Ward numerator obeys
\[
 -P/(A_+A_-)\ge (X_+Y_-+X_-Y_+)/4.
\]
The minimization has no \(2r_\sigma+s_\sigma\le1\) gate. The prior sign test remains available if a balance estimate for \(A_+/A_-\) is not obtainable.

## Finite compact tolerance

For all 20 admitted cutoffs \(36\le N\le93\) with \(h=6\) at \(N=39\) and \(h=5\) otherwise, suppose:
- \(U_\sigma(j)/A_\sigma\) and \(D_\sigma(a)/A_\sigma\) are at most **6 times** the corresponding compact ratios for both spins, with no comparator lower inequalities.
- \(A_+/A_-\) lies between half and twice the compact major balance.

Using full spatial multiplicities, the compact spatial zero covariance, and both AP arcs at 48-digit directed precision, [the replay](check_ward_heavy_reflected_interpolation.mjs) certifies a common strict bound \(18/1000\) on the normalized negative numerator under these hypotheses. The smallest certified bound is approximately \(0.0188884\) at \(N=39\). This is an alternative, not an assumption of the original test: upper tolerances are looser and lower late-clock comparisons are removed, but the balance is new. For \(N\ge96\) the older certificate applies unchanged under its own assumptions. In particular the new inequalities are not a measured interacting mean, and the desired gauge-integrated sign and orientation remain open.