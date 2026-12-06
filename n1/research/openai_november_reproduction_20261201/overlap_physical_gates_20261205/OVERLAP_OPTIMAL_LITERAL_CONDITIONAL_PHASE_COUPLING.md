# Optimized actual conditional phase coupling and a signed tail certificate

The phase below is the original real literal curvature–gluino \(J=n_m/T_m\) at the actual positive microscopic AP overlap mass and original shifted terminal. The unchanged target is the literal \(W_\beta|n_m|\) law. This gives an exact optimum among same-exterior reversible proposals before the true Metropolis correction, and a finite-threshold signed supplier. It does not claim the supplier has favorable sign or an ambient nonvanishing phase overlap.

## Either genuine positive proposal law, with the same literal target

Take the actual positive-top law \(\nu\propto W_\beta T_m\) and let the proposal law \(\pi\) be either \(\nu\) itself, with \(Y=J\), or the true geometric positive marked law \(\rho=P_\times\nu/\nu P_\times\), with \(Y=J/P_\times\). For the primitive two rows, \(P_\times=\sqrt{R_fR_g}=0\) implies the corresponding row and thus \(J\) vanish, so cells outside its support contribute no mass to the original target. In either choice, with \(H=\pi|Y|>0\), the stationary law after exact endpoint factor \(\min(1,|Y(y)|/|Y(x)|)\) is precisely the original literal absolute law \(\mu=|Y|\pi/H\), not a positive proxy.

Fix any collection of movable links (e.g. the genuine off-source temporal block) and let \(e\) be its fixed exterior. All inner probabilities are actual normalized \(\pi^e\), and all exteriors use the genuine \(\pi^{\mathrm{ext}}\). Set
\[
 p_+^e(t)=\pi^e(Y>t),\qquad p_-^e(t)=\pi^e(Y<-t),\qquad t\ge0 .
\]
Assume only standard Borel link coordinates and the actual regular conditional probabilities; for each finite cutoff \(Y\) is bounded here, respectively by the microscopic inverse times the actual row norms or by \(C/\sqrt m\) in geometric units. The latter uses \(R_u\ge c\|u\|^2\) and \(\|G u\|\le m^{-1/2}\sqrt{R_u}\).

## Exact optimum over true same-exterior reversible proposals

Let \(K^e\) be any reversible proposal for the genuine conditional \(\pi^e\), allowed to move its entire designated block but not the exterior. Its conditional joint flow \(\Gamma^e(dx,dy)=\pi^e(dx)K^e(x,dy)\) is a symmetric coupling of \(\pi^e\) with itself. The actual accepted, two-way, strict sign crossing at stationarity is
\[
 \mathcal F(K)=\frac1H\int\pi^{\mathrm{ext}}(de)
    \int \min(|Y_x|,|Y_y|)\mathbf1_{Y_xY_y<0}\,\Gamma^e(dx,dy).
\]
Layer cake bounds the integrand by \(2\int_0^\infty \min(p_+^e(t),p_-^e(t))\,dt\): each oriented high-amplitude crossing has both true top/marked marginals as capacity constraints. This bound is simultaneously attainable at every threshold. Let \(q_\pm^e(u)\), \(0<u<p_\pm^e(0)\), be the decreasing positive amplitudes sorted by their genuine conditional proposal-mass coordinates. For \(0<u<\min(p_+^e(0),p_-^e(0))\), pair the two points with respective amplitudes \(q_+^e(u),q_-^e(u)\), using the actual regular conditional configuration distributions at those signed amplitudes. Add the transpose pairing, and send all leftover mass through the identity coupling. At an amplitude atom, the corresponding quantile interval is split proportionally by this sampling construction, so no nonatomic-amplitude assumption is needed. All quantiles and disintegrations can be chosen as measurable probability kernels in the exterior (finite product compact manifolds and real test observables). The resulting symmetric measure has exactly the genuine \(\pi^e\) marginal. It is an actual conditional proposal on the original configuration space, not a new gauge law. It need not be a smooth map or respect an additional displacement bottleneck; the optimum is over arbitrary motions within the specified block.

Thus the exact optimum is
\[
 \mathcal F_*=\frac2H \int\pi^{\mathrm{ext}}(de)\int_0^\infty
      \min(p_+^e(t),p_-^e(t))\,dt .
\]
Equivalently \(\mathcal F_*=1-H^{-1}\int\pi^{\mathrm{ext}}(de)\int|p_+^e(t)-p_-^e(t)|\,dt\). For comparison the genuine independent conditional heatbath with the same \(|Y|\) correction has exactly \(2H^{-1}\int\pi^{\mathrm{ext}}(de)\int p_+^e(t)p_-^e(t)\,dt\), by the same layer cake. Thus quantile coupling can improve the phase-crossing rate without substituting its raw opposite-sign occurrence for the accepted rate. For example two opposite-sign tails of proposal mass \(\varepsilon\) at a common large amplitude \(L\), with a remaining node, give independent accepted crossing \(\varepsilon\) versus matched crossing 1, since \(H=2\varepsilon L\); this is an algebra example, not an ambient field model.

A cofinal sufficient condition is now explicit in **actual** weights: if \(E\) has literal absolute exterior mass \(r_0\), and for every such \(e\) both tails retain true conditional mass \(\ge p_0\) above \(c\,H_e\), \(H_e=\pi^e|Y|>0\), then \(\mathcal F_*\ge 2r_0 c p_0\). No square-root overlap, path acceptance ratio, or mixing bound is assumed. Conversely no same-exterior \(\pi\)-reversible proposal can beat the actual measured tail-overlap integral. The certified coherent exterior charts from the companion analysis may carry both signs but have negligible literal exterior mass, and do not meet this test.

## This does not determine signed orientation; an exact auditable signed supplier

Let \(\sigma=\pi Y/H\), the original normalized signed imbalance. Exactly
\[
 \sigma=\frac1H\int\pi^{\mathrm{ext}}(de)\int_0^\infty
             [p_+^e(t)-p_-^e(t)]\,dt ,
 \qquad |\sigma|\le1-\mathcal F_* .
\]
In particular a **large** optimized crossing rate can force small imbalance but cannot certify its sign. The optimally paired accepted crossing is itself symmetric. The signed certificate uses the true **direction** of the residual tail mismatch, equivalently the signed amplitude excess on matched quantile coordinates plus the signed unmatched tail amplitude. Conditional dominance \(p_+^e(t)\ge p_-^e(t)\) for all thresholds and almost every true exterior, with strict integrated excess, would give a physical signed lower. It is not a consequence of positive-crossing flux. Reversing source signs leaves every accepted rate unchanged up to exchanging the sign-conditioned labels while reversing this signed excess.

There is a practical finite-threshold supplier with a uniform resolution error: take a grid \(0=t_0<t_1<\cdots<t_L\) spanning the true amplitude upper range, and mesh \(\Delta=\max(t_{j+1}-t_j)\). Then
\[
 L_{\rm sign}=\frac1H\sum_j(t_{j+1}-t_j)
  \int\pi^{\rm ext}(de)\,[p_+^e(t_{j+1})-p_-^e(t_j)]
 \ \le\ \sigma\ \le\
 \frac1H\sum_j(t_{j+1}-t_j)
  \int\pi^{\rm ext}(de)\,[p_+^e(t_j)-p_-^e(t_{j+1})].
\]
The bracket width is at most \(\Delta\,\pi(Y\ne0)/H\le\Delta/H\) by monotone telescoping. This method retains the denominator and genuine conditional weights (and any subsequent finite-precision or quadrature errors must enlarge the certified bracket). For flux, replace the corresponding brackets by the minima of both lower or both upper tail endpoints, with width at most \(2\Delta\,\int\min(p_+^e(0),p_-^e(0))d\pi^{\rm ext}/H\le\Delta/H\). The same results apply to an interval-capped grid with a separate controlled signed/absolute tail remainder. They specify exact score-relevant quantities to estimate under the actual inhomogeneous rough exteriors. No favorable tail orientation, positive cofinal overlap, efficient sampler, or score is claimed.


A finite simpler realization of the one-threshold lower criterion needs only the **two actual truncated conditional draws**. For fixed \(e,t\), let \(q_e=\min(p_+^e(t),p_-^e(t))\). On a positive-tail point propose the actual conditional negative-tail draw with probability \(q_e/p_+^e(t)\), and likewise for a negative-tail point with probability \(q_e/p_-^e(t)\); otherwise stay put. This is exactly reversible for the genuine \(\pi^e\) (its two oriented flow densities are transposes of the product of the true truncated conditional measures with common mass \(q_e\)), including zero-tail cases as identity. The genuine \(|Y|\) correction then yields \(\mathcal F\ge 2t\int q_e\,d\pi^{\rm ext}/H\). A finite threshold-bin quantile matching is obtained the same way by coupling true top mass across amplitude bins and drawing actual configurations conditional on the chosen bin; it achieves the lower threshold step-function envelope, avoiding any need to sample an exact single-amplitude level set. No conditional sampling efficiency or favorable tail mass is proved.
