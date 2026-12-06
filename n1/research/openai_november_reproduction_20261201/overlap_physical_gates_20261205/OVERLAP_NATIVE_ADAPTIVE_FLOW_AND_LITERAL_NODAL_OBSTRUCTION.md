# Native adaptive reversible flows: true-top construction and a literal-absolute nodal obstruction

Keep original compact adjoint AP overlap at the physical positive micro-mass, actual rooted terminal \(A_m\), true Wilson/collar weight \(W_\beta\), and literal real \(J=n_m/T_m\). Write \(v=W_\beta T_m\), \(w=v|J|=W_\beta|n_m|\), \(Z_{\rm abs}=\int w\,dU\), \(\nu=v\,dU/\int v\), \(\mu=w\,dU/Z_{\rm abs}\) in original product Haar coordinates. Several links, including spatial links away from the source stencils, are allowed to move. No alternative gauge measure, continuum approximation, or sign surrogate is used. The result separates exact positive-top preservation (which permits a finite sign jump) from preservation of the literal absolute law throughout a smooth trajectory (which does not).

## A native adaptive top-preserving flow using one temporal and one spatial slot

Use the known same-exterior strict opposite-sign pair on a proper native temporal \(U(1)\) chord. Its existence follows from the genuine positive-mass terminal pulse signs: they differ only on off-source temporal links, and the coordinate-hybrid argument can retain strict endpoints and choose an opposite-sign adjacent pair. The native short chord lies in the original strict admitted support. Pick a second, spatial link outside both literal source supports and all paths used to choose the chart frame, with a small open slot about its fixed value. By continuity and strict collar slack there is an admitted two-coordinate rectangle \((s,t)\) around the segment between the two strict signs, with \(t=0\) the original spectator value. Keep all remaining raw links and both transverse Haar coset coordinates fixed.

Choose the two angular coordinates using invariant subgroup Haar disintegration, so their conditional reference density is constant in \(ds\,dt\). The corresponding generators commute because the updated links are distinct and their axes are held fixed in this exterior; alternatively absorb any chosen smooth coordinate Haar density in \(v_e\). A gauge-covariant choice on an open exterior patch is possible using two nonparallel genuine based plaquettes in a frozen rough compact region, normalizing their two directions to obtain an adjoint frame, and transporting it along fixed frozen paths to the endpoints of the two chosen slots. Fix the axis of the known temporal chord in components of this frame at the reference exterior and continue those components; strict signs persist in a sufficiently small open neighborhood. The known sparse compact defects supply such a generic frame, with both chosen slots outside it. This is covariance of the coordinate choice, not independence of the physical exterior. No dependence on already moved coordinates is needed.

For a smooth stream \(\psi_e(s,t)\) supported strictly inside the chart, define the actual conditional vector field
\[
 X_e=\frac1{v_e(s,t)}
       \big[(\partial_t\psi_e)\partial_s-(\partial_s\psi_e)\partial_t\big],
 \qquad v_e=(W_\beta T_m)|_e>0 .
\]
Its conditional divergence with respect to the **original** \(v_e\,ds\,dt\) is exactly zero by equality of mixed partials, even with the full actual determinant, collar and terminal changes. Extend by zero outside its compact support and, if desired, smooth-gate in the unchanged exterior. On the line \(t=0\) in a corridor joining the two original signed points, take \(\psi_e=\kappa_e t\) locally there (times a cutoff equal to 1 on that corridor). The flow follows \(t=0,\ \dot s=\kappa_e/v_e(s,0)\). Choosing the signed \(\kappa_e=\int_{s_+}^{s_-} v_e(s,0)\,ds\) sends the chosen positive point to the strict negative point in time 1. This is legitimate with signed direction of the corridor; it uses a true real conditional integral, not an analytic estimate for its density. Nearby points/exteriors remain strict by continuity. The map and its inverse preserve the exact top law conditionally and globally. Propose their equiprobable mixture and correct with the actual literal \(|J|\) ratio. There is strictly positive accepted sign-crossing flux at each cutoff of the previous genuine sign-pair construction, because there is an open common-exterior neighborhood and positive original endpoint weights there. The flow is allowed to have nonzero spatial velocity off the central line and need not preserve Wilson action alone. This is a native top-preserving construction, not an efficient sampler, and it gives no uniform rate on these potentially rare exteriors.

## Exact obstruction to phase change during a smooth absolute-preserving motion

For any smooth family of diffeomorphisms \(\Phi_s\), \(0\le s\le1\), \(\Phi_0=I\), write \(j_s=|\operatorname{Jac}_{\rm Haar}\Phi_s|\) and \(\widetilde w_s(U)=w(\Phi_s U)j_s(U)\). The signed density \(W_\beta n_m\) is continuous on the strict original support and can be extended by zero across the smooth compact collar boundary. If the literal absolute law is preserved at **every** intermediate time, then \(\widetilde w_s=w\) almost everywhere, hence everywhere on the continuous positive chart. For any initially positive-weight field, \(\Phi_s U\) cannot then pass through a literal node or leave positive support. Its literal sign cannot change. The same conclusion holds if the entire path has a strictly positive relative lower \(\inf_s\widetilde w_s(U)/w(U)>0\) on the states under consideration. An endpoint-only absolute-preserving map need not satisfy this: at intermediate times a true nodal or support deficit is necessary. This obstruction applies to gauge-covariant, adaptive or coupled spatial–temporal smooth maps, not just affine Wilson symmetry or a one-link choice.

## Quantitative phase cost for approximate preservation

For any such time-dependent flow with velocity field \(X_s\), a forward/inverse equiprobable proposal with its correct literal target and Haar Jacobian has accepted crossing probability
\[
 \mathcal F=\frac1{Z_{\rm abs}}\int
   \min(w(U),\widetilde w_1(U))\,\mathbf1_{J(U)J(\Phi_1 U)<0}\,dU .
\]
The reverse branch gives the same integral by change of variables. On an accepted opposite-sign candidate, at some intermediate \(s_*\) the signed density is zero, hence \(\widetilde w_{s_*}=0\). For any \(p\ge1\), pointwise total variation on both subintervals and Hölder on \([0,1]\) therefore give
\[
 \min(w(U),\widetilde w_1(U))
 \le 2^{-p}\int_0^1\big|\partial_s\widetilde w_s(U)^{1/p}\big|^p\,ds .
\]
For rigorous treatment of zeros first apply it to \((\widetilde w_s+\varepsilon)^{1/p}-\varepsilon^{1/p}\); then let \(\varepsilon\downarrow0\), using the derivative bound \((\widetilde w_s+\varepsilon)^{1-p}|\widetilde w_s'|^p\le\widetilde w_s^{1-p}|\widetilde w_s'|^p\) on the positive set. The derivative is zero almost everywhere on its zero level set for a Lipschitz path density. If the resulting cost is infinite the inequality is still valid, but uninformative. One may work entirely in strict interior supports, or through smooth compact collar zeros with the stated continuous signed extension.

Changing variables along each true diffeomorphism, and using the Haar-divergence Jacobian, gives the actual law bound
\[
 \mathcal F\le (2p)^{-p}\int_0^1
     \mathbb E_{\mu}\left|\operatorname{div}_{\rm Haar}X_s+
           X_s\log(W_\beta T_m)+\frac{X_s J}{J}\right|^p\,ds .
\]
The displayed constant uses dimensionless duration 1. For duration \(T_{\rm run}\), multiply the time-integral bound by \(T_{\rm run}^{p-1}\), directly from Hölder. All logarithms here are used only where \(w>0\). This is an **integrated literal absolute-density defect**, not the change in pure Wilson action, not a bound from a conditional Haar variance, and not an endpoint density-contrast estimate. It quantifies the necessary intermediate defect even if a proposal is an excellent endpoint match. A large signed flow cannot be created by dynamics that is nearly divergence-free in this actual \(L^p(\mu)\) path sense.

For an actually top-preserving flow the first two terms cancel **exactly**, keeping the genuine collective/source derivative: for \(p=1\), its right side is \(\frac1{2H}\int\nu|X_sJ|\,ds\), where \(H=\nu|J|\). If the literal source stencils are fixed and the source-direction speed is bounded as \(|X_sJ|\le M_s P_\times\) by the true native donor-plus-terminal weighted-arm budget (with optional spatial off-source coordinates), higher moments obey
\[
 \mathbb E_\mu|X_sJ/J|^p\le
 M_s^p\,\frac{\nu P_\times}{H}\,
 \mathbb E_{\rho}\bigl[\mathbf1_{Y>0}Y^{1-p}\bigr],
 \qquad \rho=P_\times\nu/\nu P_\times,\quad Y=|J|/P_\times .
\]
If the original geometric marked small-ball CDF satisfies \(\rho(0<Y\le t)\le C t^\alpha\) for \(0<t\le1\), the last factor is \(\le1+C(p-1)/(\alpha-p+1)\) when \(1\le p<1+\alpha\), by layer cake. No such cofinal exponent or actual small \(\nu P_\times/H\) is assumed. If the candidate changes literal source stencils, their true differentiated rows also enter \(X_sJ\); the conditional formula and obstruction themselves remain valid, but the earlier off-source arm bound alone then cannot be used. Discontinuous maps and general optimized conditional couplings are not covered by this continuous-flow obstruction. No ambient sign lower or score change is claimed.
