# Same-history positive mass comparison from integrated susceptibility

Keep the original Wilson–Majorana sea at \(\beta_N=4\log N\), volume \(V=N^4\), and antiperiodic seam. Only this note fixes the sea mass to a compact **positive** interval \(I=[a,b]\subset(0,1/2592]\). Write \(\mu_m\) for the resulting normalized positive gauge law. The [native susceptibility result](endpoint_pressure_curvature_coefficient.md#mass-insertions-and-the-full-two-loop-susceptibility), eq. (4), gives
\[
 \eta_N=\frac{\beta_N}{V}\int_I \operatorname{Var}_{\mu_m}(X_m)\,dm\longrightarrow0,\qquad X_m(U)=\partial_m\log p_m(U).
\]
The same proof pins the single-valence expectation uniformly for valence and sea masses in \(I\). These inputs imply two distinct same-history comparisons.

**Short mass steps with full marked laws.** Put \(h(\mu,\nu)=\|\sqrt{d\mu/d\rho}-\sqrt{d\nu/d\rho}\|_{L^2(\rho)}\), with any common dominating law. Finite-cutoff positivity and differentiability give
\[
 \partial_m\sqrt{d\mu_m/d\rho}
   =\tfrac12(X_m-\mathbb E_{\mu_m}X_m)\sqrt{d\mu_m/d\rho}.
\]
Integrating this identity and applying Cauchy–Schwarz in the mass parameter yields, uniformly for \(u,v\in I\),
\[
 h^2(\mu_u,\mu_v)\le \frac{|v-u|}{4}
 \int_{\min(u,v)}^{\max(u,v)} \operatorname{Var}_{\mu_m}(X_m)\,dm
 \le \frac{|v-u|V}{4\beta_N}\eta_N.
\]
Thus all positive mass steps of length at most \(C\beta_N/V\) have \(h=o(1)\), without a pointwise susceptibility bound. More generally the same holds for steps of width \(L_N\beta_N/V\) if \(L_N\eta_N\to0\). For any fixed measurable test \(F=F_N(U)\) with finite second moments at both masses,
\[
 |\mathbb E_{\mu_u}F-\mathbb E_{\mu_v}F|
 \le h(\mu_u,\mu_v)\sqrt{2(\mathbb E_{\mu_u}|F|^2+\mathbb E_{\mu_v}|F|^2)}.
\]
This compares a **common** mark. If the actual physical mark changes with the bare mass, add \(\mathbb E_{\mu_v}(F_u-F_v)\) or its opposite-cut version and control it separately. For a product of two independent native histories the squared Hellinger error is at most the sum of the one-history squared errors, from multiplication of affinities. None of these statements requires the gauge field to be independently resampled inside a history.

**Finite mass displacements: only a relative free-energy statement.** Integrate the pinned first-valence insertion from \(u\) to \(v\) with sea fixed at \(u\), and compare with the difference of the two dynamical partition logarithms. The flat Pfaffian ratio cancels exactly:
\[
 D(\mu_u\Vert\mu_v)=
 \log(Z_v/Z_u)-\mathbb E_{\mu_u}\log(p_v/p_u)=o(V/\beta_N)
\]
uniformly on \(I^2\), including the reverse divergence. For \(q\in[0,1]\) put \(A_q=\int(d\mu_u/d\rho)^{1-q}(d\mu_v/d\rho)^q\,d\rho\). Hölder gives \(A_q\le1\); Jensen using each endpoint gives
\[
 0\le-\log A_q\le \min\{qD(\mu_u\Vert\mu_v),(1-q)D(\mu_v\Vert\mu_u)\}.
\]
Hence interpolating between the two exact Pfaffian weights has no additional pressure at speed \(V/\beta_N\). This does not imply order-one affinity for fixed displacements: even two-point distributions \((1-\epsilon,\epsilon)\) and \((\epsilon,1-\epsilon)\), with \(\epsilon=e^{-\sqrt{V/\beta_N}}\), have both KL divergences \(o(V/\beta_N)\) while \(A_{1/2}\to0\).

The short-step estimate controls a true normalized native comparison on the positive-mass sea, and the two statements separate total-variation-scale matching from pressure-scale matching. Neither crosses the pole, proves a lower bound on a normalized signed Ward signal, or closes X2 or X3.
