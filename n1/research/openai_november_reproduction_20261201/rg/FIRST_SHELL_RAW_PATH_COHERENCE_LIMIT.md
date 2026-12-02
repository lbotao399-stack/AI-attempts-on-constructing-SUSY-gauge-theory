# First-shell straight histories lose coherence beyond the inherited stiffness scale

Condition on the original fine field and the native first site and bond tags. On any oriented straight segment of \(q\) distinct first-shell edges the actual edges are \(V_e=W_e Q_e\) (with inversion on a reversed step). The \(W_e\) are independent central SU(2) noises with density proportional to \(\exp(k\cos\theta)\). For the ordered product \(P(V)\), pulling all deterministic factors to the end gives \(P(V)P(Q)^{-1}\) as an ordered product of deterministic conjugates of each noise or its inverse. Centrality and inversion symmetry give the exact \(q\)-fold convolution on this relative transporter. In the fundamental representation,
\[
 \mathbb E[P(V)\mid U,\mathrm{tags}]=a(k)^q P(Q),\qquad a(k)=\mathbb E\cos\theta .
\]
For the adjoint the attenuation is \(\kappa(k)^q\), \(\kappa=(4\mathbb E\cos^2\theta-1)/3\). Radial integration by parts gives \(k\mathbb E\sin^2\theta=3\mathbb E\cos\theta\). Also \(a(k)\to1\) by radial concentration, and the probability of \(\cos\theta<0\) is \(O(e^{-ck})\) by comparison with a fixed positive cap. Using \((1-\cos^2\theta)/2\le 1-\cos\theta\), and \(1-\cos\theta\le 1-\cos^2\theta\) on the positive half, proves \(1-a(k)\asymp k^{-1}\) as \(k\to\infty\).

For any anchored reference \(S\) measurable in those same fine variables and tags, even if it differs from \(P(Q)\), let \(x=\frac12\operatorname{Re}\operatorname{tr}(P(V)S^{-1})\). Then \(\mathbb E x\le a(k)^q\) and \(x\ge-1\), hence for \(0<\epsilon<\pi/2\)
\[
 \Pr(\theta(P(V)S^{-1})\le\epsilon\mid U,\mathrm{tags})
 \le\frac{1+a(k)^q}{1+\cos\epsilon}.
\]
For \(q\ge C_\epsilon k\) this is bounded by \(p_\epsilon<1\), independent of the conditioning. Distinct edge-disjoint segments have independent products conditionally, so \(M\) such required cap events cost at most \(p_\epsilon^M\). This survives integration of all later normalized gauge kernels for the event fixed at the first shell. It also bounds the same event for the supremum of weighted **original fine** source coefficients in signed vacuum units in the angular strip: condition with the all-degree fine dominate \(H_a(U)\), then integrate and use \(Z_{\rm clip}/Z_m=1+O(e^{-c\beta^2})\) as in [the physical marked calendar](PHYSICAL_MARKED_FORWARD_LOGLOG_CALENDAR.md). This step does not reweight by any later conditional Pfaffian.

For \(k>0\) the only scalar deattenuation of this raw matrix with the displayed conditional mean equal to \(P(Q)\) is multiplication by \(a(k)^{-q}\), since \(a(k)>0\). In normalized Hilbert–Schmidt norm its conditional squared error is exactly \(a(k)^{-2q}-1\): both undamped path matrices have norm one. Thus an unbiased correction of the raw long path by a scalar does not keep its \(L^2\) norm bounded once \(q/k\to\infty\).

At \(q=3^{d-1}\) and \(k\asymp\log N\), certifying a proof chart by the coherence of all such long **first-shell straight** probes cannot extend through an \(O(\log N)\) calendar. This does not contradict [the short actual common-history gap](ACTUAL_GROWING_GOOD_CELL_GAP.md), nor does it rule out a scale-local renormalized variable, a covariant block estimator averaging paths, or the generated RG trajectory.
