# Scale-local conditional innovations for the actual forward transport

The [raw path coherence limit](FIRST_SHELL_RAW_PATH_COHERENCE_LIMIT.md) prevents using uniformly close long straight fine references. Here the reference is the *realized predictable* coarse field at the next scale. Use unchanged native forward gauge kernels and no gauge or Pfaffian reweighting at the step being conditioned on. Reveal incoming history and the current site and bond tags; then \(V_e=W_e Q_e\), with independent central primitive \(W_e\) and deterministic conditional predictors \(Q_e\). All predictions may be nonflat and noncommuting. The symbols \(Q_e\) here are links; write \(Q_{\rm av}(V)\) for the ratio-three fermion average.

For any fixed path of \(q\) distinct underlying unoriented edges, length \(q\le4\) for a monotone ratio-three path, its expected transported matrix in representation \(\varrho\) is \(u_\varrho(k)^q\varrho(P(Q))\). The scalar \(u_\varrho(k)\) is \(a(k)=\mathbb E\cos\theta\) for the fundamental representation and \(\kappa(k)=(4\mathbb E\cos^2\theta-1)/3\) for adjoint. This follows by moving each native noise past deterministic transports, using centrality and inversion symmetry. For either representation \(u_\varrho(k)=1-O(k^{-1})\), strictly positive at sufficiently large \(k\). Inverses are only of these fixed positive constants.

## Vector transport of the actual ratio-three average

At a fine endpoint in a centered cell with displacement \(z\in\{-1,0,1\}^4\), all monotone paths in the convex average have length \(q=|z|_1\), even when their words differ. Consequently the actual adjoint field average has conditional mean
\[
 R=\mathbb E[Q_{\rm av}(V)\mid{\cal F}_{\rm pre}]
       =Q_{\rm av}(Q_{\rm pred})D_\kappa,\qquad
 D_\kappa(z)=\kappa^{|z|_1}.
\]
Here \(D_\kappa\) is an explicit cellwise site diagonal, not an attenuation attached to a long constituent fine line. For a fixed input vector \(x\) measurable before the step, each path's centered adjoint unitary channel has second moment \(1-\kappa^{2q}\) on that vector, since its mean is \(\kappa^q\) times a deterministic unitary matrix. Jensen for the convex path average, then Cauchy–Schwarz on the \(3^4\) entries normalized by \(3^{-2}\), and disjointness of the cells, give
\[
 \mathbb E[\|(Q_{\rm av}(V)-R)x\|^2\mid{\cal F}_{\rm pre}]
 \le C k^{-1}\|x\|^2 .
 \tag{1}
\]
No independence between the terms of a single cell is needed. Each realization and its mean are contractions on these units. The optional compensated test \(\widetilde Q_{\rm av}=Q_{\rm av}(V)D_\kappa^{-1}\) has **exact** conditional mean \(Q_{\rm av}(Q_{\rm pred})\), conditional centered square bound \(Ck^{-1}\|x\|^2\), and deterministic norm difference \(O(k^{-1})\) from the actual \(Q_{\rm av}(V)\). The physical Gaussian kernel remains the original one.

There is an adapted product estimate without assuming that predictors on different steps are independent. Let \(Q_j\) denote the actual average using the \(j\)-th new noisy links, \(R_j\) its conditional mean before that noise, and use the two updates on the **same** realized history, starting from \(x_0=y_0\) measurable before the first step:
\[
 x_j=Q_j x_{j-1},\quad y_j=R_j y_{j-1},\quad
 x_j-y_j=R_j(x_{j-1}-y_{j-1})+(Q_j-R_j)x_{j-1}.
\]
Both inputs and \(R_j\) are predictable at the displayed step. The squared cross term of the two summands has conditional mean zero. Use (1), \(\|x_{j-1}\|\le\|x_0\|\) and \(\|R_j\|\le1\) to obtain
\[
 \mathbb E\|x_d-y_d\|^2\le C\sum_{j\le d} k_j^{-1}\,\mathbb E\|x_0\|^2
\]
for deterministic strengths (an adapted weighted expectation is equally valid). This comparison is to a predictable, **random** product on that history, not to a fresh deterministic recursion. At \(d\asymp\log N\) and \(k_j\asymp\log N\) the bound is \(O(1)\), not \(o(1)\); further physical attenuation or averaging would be required to close an induction.

## Sharper scalar curvature innovations

Consider a fixed simple loop of \(q\) distinct edges, e.g. a plaquette, with fixed \(q\). Write \(t=\tfrac12\operatorname{Re}\operatorname{tr}P(Q)\). The product of noises relative to \(P(Q)\) has the central \(q\)-fold convolution. Writing its quaternion coordinates as \(s,\mathbf v\), rotational covariance gives \(\mathbb E s=a^q\), \(\mathbb E s^2=(1+3\kappa^q)/4\), \(\mathbb E v_i v_j=(1-\kappa^q)\delta_{ij}/4\), and \(\mathbb E s v_i=0\). Hence \(F=1-a^{-q}\operatorname{Re}\operatorname{tr}P(V)/2\) has exact conditional mean \(1-t\) and
\[
 \operatorname{Var}(F\mid{\cal F}_{\rm pre})
 =a^{-2q}\!\left(
 t^2[(1+3\kappa^q)/4-a^{2q}]
              +(1-t^2)(1-\kappa^q)/4\right)
 \le C_q[(1-t^2)/k+k^{-2}].
 \tag{2}
\]
Indeed \(\operatorname{Var}(s)\le \mathbb E(1-s)^2=O_q(k^{-2})\) by the chord triangle inequality and the fourth chord moment of a single radial Wilson noise. That moment follows from integrating \(\theta^4\sin^2\theta\,e^{-k(1-\cos\theta)}\) and normalization of order \(k^{-3/2}\). Thus a flat or \(1-t^2=O(k^{-1})\) predictable plaquette has scalar conditional variance \(O(k^{-2})\), sharper than matrix-entry variance.

For predictable scalar coefficients \(b_{j,p}\) on a family of fixed-length probes with edge overlap degree at most \(D\), the stage sum of the centered \(F_{j,p}\) is a martingale increment; conditionally, disjoint loops have zero covariance. Expanding the squared sum and using Cauchy–Schwarz on neighbor pairs proves an upper bound \(C_q(D+1)\sum_p |b_{j,p}|^2[(1-t_{j,p}^2)/k_j+k_j^{-2}]\). Actual stage increments have exact orthogonality across stages. A spatial average with \(|b_{j,p}|\le1/M\) on \(M\) probes incurs \(O(M^{-1})\) at that stage. If there is one bounded total overlap family per shell and all predictable loop energies satisfy \(1-t^2=O(k^{-1})\), summing \(O(\log N)\) shells at \(k_j\asymp\log N\) costs \(O(1/\log N)\) even without spatial averaging. That latter energy hypothesis on the generated course is not proved here.

Each bound applies in absolute variation with all weighted original fine coefficient comasses on the angular strip by integrating first with \(H_a(U)\) as in [the physical marked calendar](PHYSICAL_MARKED_FORWARD_LOGLOG_CALENDAR.md). That weight is measurable before the complete forward run and preserves conditional martingale identities; dividing by the true \(Z_m\) costs \(Z_{\rm clip}/Z_m=1+O(e^{-c\beta^2})\). With bare signed source coefficients depending only on \(U\), the original normalized expectation of a single predictable centered increment vanishes exactly. A subsequent source or vacuum reweight depending on newly sampled noise does not inherit these properties; such mixed covariances need their own estimate. The predictable loop energy and vector norms are not the physical Ward or gauge matching coordinates without that step.
