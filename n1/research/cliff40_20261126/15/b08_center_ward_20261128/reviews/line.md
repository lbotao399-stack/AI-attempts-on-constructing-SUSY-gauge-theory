# Independent review of the straight adjoint-line bound

Human operator Li Botao. Independent AI reviewer OpenAI Codex, transfer_review. Issue 149, B08.3, 28 November 2026 in Los Angeles. Scope is the original pure-gauge integral defining the highest mass coefficients, including both complete clovers. The normalization $Z_{\rm g}$ is its unmarked pure Wilson partition function. The transfer norm extension below was contributed by this reviewer. [Original definitions, (10), (14), (16a), (17a), (20)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6e6b8a885167a7d4005d531344b4b8f713c34380/n1/research/cliff40_20261126/15/b08_theta_interface_control/scope/absolute_original_determinant_anchor.md)

At different times on the same straight line, two temporal links lie on different temporal cuts. Each elementary temporal plaquette uses two temporal bonds on **one** cut at two distinct spatial vertices. The pure-gauge Wilson law thus factors in the selected line bonds when their complement is fixed. The six-staple quaternion sum has length $r\le6$. With $z=\beta r$ and the staple direction fixed, the conditional adjoint expectation is the associated rotation multiplied by $I_3(z)/I_1(z)$, where $I_j$ is the modified Bessel function. This scalar is zero when $r=0$. Reversing the bond transposes the rotation and preserves the norm. Conditional factorization and this Haar multiplier are prior results. [Original partial Wilson link integration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/wilson/signed_window/one_link_axial_scalar.md) · [Temporal specialization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_staple_charge_response.md)

For $z>0$, integration by parts in the radial integral makes $I_3/I_2$ the mean of $x$ with weight $e^{zx}(1-x^2)^{3/2}$ on $[-1,1]$. It lies strictly between zero and one. The recurrence $I_1-I_3=4I_2/z$ gives
$$
 \frac{I_3}{I_1}=\frac{z(I_3/I_2)}{4+z(I_3/I_2)}
 <\frac{z}{4+z}\le\frac{6\beta}{4+6\beta}.
$$
On a magnetic term every line bond is available. The electric clovers at times zero and $u$ can depend on line bonds starting at times zero and $u-1$ respectively. Condition on these two bonds with the exterior. For $u=2$ the resulting empty product has norm one. Each leaf color vector has norm at most $1/2$, hence each clover at most $2$; summing the three planes costs $12$. The signed time-reflection convention and strict positivity come from (20) and its nonzero-mark proof. Setting $\rho=6\beta/(4+6\beta)$ gives
$$
 0<B(u)/Z_{\rm g}\le12\rho^u,\qquad
 0<-E(u)/Z_{\rm g}\le12\rho^{u-2}.
$$
On $\beta=4\log N$, one has $\rho^v\le e^{-v/(1+6\log N)}$. For $u=N/3,N/3-1$, even $v=u-2$ satisfies $v/[(1+6\log N)\log N]\to\infty$, which proves decay faster than every inverse power of $N$.

For the entire one-step adjoint transfer, insert the gauge projectors (16a) on the output of $T=MKM$. At fixed spatial input and output links and fixed gauge transformations away from the marked vertex, only the six incident spatial bonds depend on its remaining transformation. Their kernel is a positive constant times the same six-staple Wilson density. The charged fiber contributes one adjoint matrix of that transformation. Its matrix-valued integral has operator norm bounded by $\rho$ times the scalar integral. The triangle inequality after the other gauge integrations leaves a pointwise bound by $\rho$ times the neutral projected kernel; the outside multipliers $M$ are positive and gauge invariant. For every covariant field $f$, its color norm $|f|$ is a neutral scalar. Iteration gives
$$
 |T_{\rm adj}^{v}f|(U)\le\rho^v(T_0^{v}|f|)(U),
 \qquad \|T_{\rm adj}\|\le\rho\|T_0\|.
$$
Thus the static adjoint energy difference in lattice units is at least $\log(1+2/(3\beta))$. The dynamical Majorana law enters the Wilson problem through additional mass coefficients. Neither of these pure-gauge bounds determines the finite-mass Ward sign. The older mass-polynomial note obtained positivity and a subexponential lower estimate for the static correlations. The present physical upper estimate is compatible with that result. [Earlier coefficient and slope review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_true_ward_leading_polynomials_review.md)
