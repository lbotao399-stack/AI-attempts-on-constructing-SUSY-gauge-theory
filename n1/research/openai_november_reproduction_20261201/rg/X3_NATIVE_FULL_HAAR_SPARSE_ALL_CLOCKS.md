# No angular cap is required on the sparse all-clock native Wilson conditional

This strengthens the companion sparse thermal-cap result to the **full SU(2) product Haar domain** on its selected original links. All original Wilson factors and the complete oriented physical Pfaffian are retained, with the physical AP seam, \(\beta=4\log N\), even \(3\mid N\), \(m=-b/\beta+\mu/N\) in the fixed small window. The number of independently integrated link coordinates is \(M\asymp N^2/\beta^2\), with \(\asymp N/\beta^2\) on all but \(o(N)\) time levels. They are sparse spatially and share neither endpoints nor elementary plaquettes. Every other fine link is frozen at the genuine nonflat static reference, and both original current mark stencils are frozen. This is not a claim about the probability of that reference, the ambient normalized cyclic ensemble, or X3 closure.

## 1. All-compact inverse on a single released link

Use the full static AP inverse \(G_0\) of the actual homogeneous nonflat background. Its site and fixed-neighbor blocks converge to those of massless free Wilson theory on the infinite four-dimensional lattice. This is a local **comparison** only, not a source or action replacement. Indeed the original symbol is uniformly invertible away from the simultaneous zeros of \(\sin p_3,\sin p_4\), and converges uniformly there to the free symbol as \(\theta,m,2\pi/N\to0\). The actual two-direction bound \(\|G_0(p)\|\le C(\sin^2p_3+\sin^2p_4)^{-1/2}\) proved in the companion note gives uniform integrability on the omitted region: a two-dimensional discrete annulus of radius \(j/N\) gives at most a fixed constant times \(1/N\) to this averaged bound, so the total with both sines at most \(\epsilon\) is \(O(\epsilon+N^{-1})\). Multiplying by a fixed nearest-neighbor phase leaves the argument unchanged. Spatial/time translation including AP seam signs gives uniform convergence for all link blocks (varying spatial links have endpoints at the same clock). The same result is uniform over the bounded \(\mu\)-window.

At the free massless field let
\[
 G^f(x,x)=g_0I,\quad G^f(x+\hat1,x)=g_1I+g_2\gamma_1,\quad
 G^f(x,x+\hat1)=g_1I-g_2\gamma_1 .
\]
The exact identity \(D^fG^f=I\) gives \(d=g_1-g_2=g_0-1/4\). These are infinite-volume four-dimensional Wilson values; parity and rotation give the displayed scalar spin coefficients and identical direction-1 values. To bound \(g_0\), set \(W=4-\sum_{\nu=1}^4\cos p_\nu\). Then
\[
 0\le g_0=\int\frac{W}{W^2+\sum_\nu\sin^2p_\nu}\frac{d^4p}{(2\pi)^4}
 \le \int\frac{d^4p}{(2\pi)^4 W}
 =\int_0^\infty [e^{-t}I_0(t)]^4dt\le\tfrac12 .
\]
For the last inequality use \(I_0(t)=(2\pi)^{-1}\int e^{t\cos x}dx\). Its logarithmic derivative \(u=I_0'/I_0\) satisfies \(u'=1-u/t-u^2\), obtained by one integration by parts in \(x\). Near zero, \(u=t/2+O(t^3)\). The barrier \(h=2t/(1+2t)\) satisfies \(h'>1-h/t-h^2\) for every \(t>0\), so the first-contact argument gives \(u\le h\). Integration yields \(e^{-t}I_0(t)\le(1+2t)^{-1/2}\). All the integrals converge in dimension four. In particular \(|d|\le1/4\).

For one genuine direction-1 link with arbitrary adjoint rotation \(R\in SO(3)\), the original Dirac update from identity is
\[
 V_e^f=\begin{pmatrix}0&-P_-(R-I)\\-P_+(R^T-I)&0\end{pmatrix},
 \qquad P_\pm=(1\pm\gamma_1)/2.
\]
In the positive spin grade there is only the lower update, and \(I+G^f_{E_e E_e}V_e^f\) is endpoint-block triangular with nontrivial diagonal \(I-d(R^T-I)\). In the negative grade the upper update gives the same conclusion with \(R\). Both inverses have bounded norm since \(2|d|\le1/2\); the off-diagonal triangle term is bounded by \(2g_0\). The bounds also apply to the reverse product \(I+V_e^fG^f_{E_e E_e}\), either by the analogous triangular calculation or by its exact resolvent identity. Because the real static background differs from identity by \(o(1)\), its update from \(R_e^0\) to arbitrary \(R\) is a uniform \(o(1)\) perturbation of \(V_e^f\). The genuine endpoint Green of the actual pole exterior converges as above. Therefore for all sufficiently large \(N\)
\[
 \sup_{e,\mu,R}\Big(\|(I+G_{0,E_eE_e}V_e)^{-1}\|
 +\|(I+V_e G_{0,E_eE_e})^{-1}\|\Big)\le C.
 \tag{1}
\]
This uses every compact \(R\), including the far-angle region, and no assertion that the full spacetime \(G_0\) operator norm is bounded.

## 2. Selected all-clock full compact Pfaffian and weak coupling

Repeat the actual placement from the sparse-cap proof, now deleting rows with total mutual cost above \(\eta_N=\beta^{-3/4}\) instead of \(1/2\). The expected total mutual cost divided by the initial population is \(O(\beta^{-3/2})\), so this still deletes only an \(o(1)\) fraction of links and an \(o(1)\) fraction of clock levels lose half their population. Keep both row and column cost envelopes (the pair cost is symmetric), including the real frozen \(\mu\) range and derivatives. On the retained endpoints write \(G_{0,EE}=D+W\), with \(D\) exactly block-diagonal in the chosen edges, and \(W\) having zero diagonal and row/column sums of block norms at most \(\eta_N\). The whole genuine Dirac perturbation \(V\) is block-diagonal over those endpoints because released edges are disjoint. It is bounded for **all** compact links; the static Woodbury factor \(I+G_{0,EE}V\) is invertible by (1) and an off-diagonal Neumann series. Its reverse and the true \(G_{U,EE}\) are bounded in endpoint \(\ell^1,\ell^\infty,\ell^2\). The same is true of \(\partial_\mu G_{U,EE}\) by differentiated Woodbury (selected \(\partial_\mu G_0\) is bounded, and \(V\) does not depend on \(\mu\)). The physical Pfaffian never vanishes on the entire connected SU(2) product, hence is positive by its actual fixed-field orientation at the reference. No cap boundary or sign truncation is used.

There is also a pointwise true off-diagonal block bound independent of \(R\). If \(W_+\) is the symmetric matrix of positive mutual Green envelopes, then
\[
 \|G_{U,E_eE_f}\|\le {\cal W}_{ef}\quad(e\ne f),
 \quad {\cal W}=C_0\sum_{j\ge1}(C_1W_+)^j,\quad
 \sup_e\sum_f {\cal W}_{ef}=O(\eta_N).
 \tag{2}
\]
Indeed subtract from the exact \(G_{U,EE}\) the block diagonal \((I+DV)^{-1}D\); the difference equals \((I+G_{0,EE}V)^{-1} W(I+VD)^{-1}\). Expand its left factor about the block-diagonal fixed inverse and apply (1). Geodesic invariant derivatives on any one actual original link have fixed-rank support and bounded first/second Dirac variations. The mixed log-Pf Hessian for distinct links is \(-\tfrac12\operatorname{Tr}(G D_f G D_e)\), of absolute size at most \(C{\cal W}_{ef}^2\), with no inverse division by physical near-zero modes other than the already actual invertibility of this reference product.

The Wilson gauge action has **no** cross term among selected links because they do not share a plaquette. Thus varying one other compact link \(f\) changes the normalized \(e\)-conditional in total variation by at most \(C{\cal W}_{ef}^2\): compare the log weights for two values of \(q_e\) along bounded-length group geodesics in \(e,f\), then normalize and use \(e^u-1\). All true conditionals are strictly positive, with no changing-support pinching. Both row and column sums of those influence coefficients are \(O(\eta_N^2)=o(1)\). This proves a weak coupling statement for the exact Pfaffian interaction of the sparse Haar product, not for dense exterior dynamics.

The true selected-coordinate conditionals additionally have thermal moments. Varying \(e\) through the entire compact group changes \(\log\operatorname{Pf}\) by a bounded amount, since the actual selected diagonal Green bound controls its fixed-rank logarithmic derivative. Its conditional density is therefore comparable, by fixed two-sided factors, to that of its exact six-staple Wilson von Mises–Fisher law. The real staple magnitude is bounded below and its center lies \(O(\beta^{-1})\) from the actual frozen link \(U_e^0\), as in the cap proof. The exact radial Haar sine density then gives, uniformly in all other field values,
\[
  \mathbb E_\nu[d(q_e,U_e^0)^p\mid q_{\ne e}]\le C_p\beta^{-p/2}
  \tag{3}
\]
for each fixed \(p\), together with a uniformly positive conditional probability for any fixed interior positive-volume rescaled thermal bump. No conditioning on a common tiny global event is used.

## 3. Physical current and complete Schur fluctuations on the compact domain

At the same real covariance conventions and frozen literal \(S_1-iS_2\) readers of the cap proof, the unperturbed normalized original-current signal is \(H_N(\mu)\alpha^2\), \(\alpha=2\sqrt2|\sin\theta\sin(2\pi/N)|\), at original AP \(r=N/3\). The actual normalized result is \((H_N(\mu)-\mathbb E_\nu F)\alpha^2\), with \(F\) the exact signed-real resolvent contraction
\[
 F=\Re\langle f_L, V(I+G_{0,EE}V)^{-1}f_R\rangle .
\]
Its unnormalized row is always the full actual \(p(U)e^{-S_W}\) times the same ordered source, and \(\nu\) uses the full same conditional partition. The rows \(f_L,f_R\) retain the two actual AP temporal factors and one coherent spatial plane, so their entrywise fiber norms are \(O(V_s^{-1/2})\) with \(\mu\)-derivatives also bounded. Write \(T=V-VG_{U,EE}V\). The exact first \(V\) term uses the native \(PVP\) spin-color cancellation, hence on link \(e\) costs \(\{\theta\,d_e+d_e^2\}/V_s\) with \(d_e=d(q_e,U_e^0)\). This follows globally from \(1-\Re w^\dagger Rw=\frac12\|(R-I)w\|^2\), which does not require small \(d_e\). By the uniform selected operator bound the second term is bounded by \(C V_s^{-1}\sum_e d_e^2\). The same bounds apply to \(\partial_\mu\) through the exact row and selected inverse derivative. Therefore the actual mean correction and the mean of its pointwise mass derivative are \(O(M/(\beta V_s))\) by (3). Even the crude pointwise uniform error \(O(M/V_s)\) tends to zero, giving the original-current positive-time conditional at the same sign and scale on the entire uncapped compact product, with no pole-zero division.

For the actual normalized fluctuations we use the exact Gibbs variance inequality
\[
 \mathrm{Var}_\nu F\le \frac1{1-O(\eta_N^2)}
 \sum_e \mathbb E_\nu\big[\mathrm{Var}_\nu(F\mid q_{\ne e})\big].
 \tag{4}
\]
Here is a direct argument rather than an assumption about the Pf measure. The uniform random-scan heatbath is the average of the \(M\) conditional expectation projections, hence positive selfadjoint on \(L^2(\nu)\). For configurations differing at one chosen site \(f\), maximal coupling of a common update removes the differing site with probability \(1/M\) and can create one at \(e\ne f\) with probability at most the TV influence in (2) divided by \(M\). Summing the **column** influence gives Hamming-distance contraction by \(1-(1-O(\eta_N^2))/M\). Concatenating one-coordinate differences extends to all starting pairs. Thus bounded functions decay uniformly to their \(\nu\) mean at this geometric rate, using the bounded Hamming metric and their finite Lipschitz oscillation. Positivity, reversibility and the spectral theorem imply the corresponding \(L^2\) spectral gap (use bounded functions, dense in \(L^2\)); its Dirichlet form is exactly the displayed sum divided by \(M\). This derives (4) for the literal coupled positive Pf conditional.

The dressed row differences obey
\[
 \|(\widetilde f-f)_e\|\le C V_s^{-1/2}(d_e+\sum_{j\ne e}{\cal W}_{ej}d_j),
\]
using \((I+G_0V)^{-1}f-f=-G_{U,EE}Vf\) and the analogous left identity. The exact differential of \(T\) has dressed rows at both ends. The free bare derivative is \(O((\theta+d_e)/V_s)\) by the same cancellation. Thus the full one-edge gradient is bounded by \(C(\theta+d_e+\sum_{j\ne e}{\cal W}_{ej}d_j)/V_s\). For two independent \(e\)-draws under its actual same-exterior conditional, integrate this bound along the two geodesics via \(U_e^0\). Their conditional squared change has true mean \(O(\beta^{-2}V_s^{-2})\) by (3), using Cauchy–Schwarz for the weighted outside term (no global independence). Combining with (4) proves
\[
 \mathrm{Var}_\nu F\le C M/(\beta^2 V_s^2).
 \tag{5}
\]
For a matching lower, choose a compact thermal bump vector field at each actual link, magnitude \(\beta^{-1/2}\) along the native own-axis direction signed by that clock's product of AP factors. The bare positive derivative there is \(\gtrsim \beta^{-1/2}/V_s\). The local dressed correction on a sufficiently small fixed thermal bump is at most \(C R/(\sqrt\beta V_s)\); the averaged off-diagonal correction costs \(O(\eta_N/(\sqrt\beta V_s))\) using (2)–(3). The bumps have uniformly positive true conditional occurrence. Thus \(\mathbb E(v\cdot\nabla F)\gtrsim M/(\beta V_s)\). Integration by parts with the complete smooth Haar weighted density gives its Stein score \(W_v=\operatorname{div}v-v\cdot\nabla U\) and \(\mathbb E FW_v=-\mathbb E(v\cdot\nabla F)\). Its second moment is bounded by a constant times \(M\) using the weighted divergence identity with \(\operatorname{tr}((\nabla v)^2)\), \(\nabla^2 U(v,v)\) and the bounded product round Ricci term. This identity follows by differentiating the divergence and integrating by parts once; the Ricci term is precisely the commutator of the two covariant derivatives. Here \(\|\nabla^2 U\|\le C\beta\) globally (Wilson local curvature, bounded diagonal Pf and (2) on all off-diagonals), \(\sum_e\|v_e\|^2\le C M/\beta\), and the bump derivatives have squared sum \(O(M)\). So Cauchy–Schwarz yields the matching \(\mathrm{Var}_\nu F\gtrsim M/(\beta^2V_s^2)\). This is the genuine full-Schur current correction, not an independence or arithmetic first-moment substitute.

At fixed \(\beta\), the actual normalized derivative is the mean of \(\partial_\mu F\) plus covariance with \(S=\partial_\mu\log\operatorname{Pf}\). The uniform selected \(\partial_\mu G_{U,EE}\) bound makes \(|\nabla_{q_e}S|\le C\); then (3)–(4) imply \(\mathrm{Var}_\nu S\le C M/\beta\). Consequently the actual score covariance is \(O(M/(\beta^{3/2} V_s))\). The bare slope \(H_N'(0)\to1/12\) survives, so a single nearby conditional mass exactly matches the exterior target \(1/2\), with scaled displacement \(O(M/(\beta V_s))\). This is an actual, fully compact, positive-signed-Pf sparse all-clock conditional calibration, still not a substitution for the unrestricted ensemble's RG mass or Pfaffian.


## Resource window, distinct from ambient coverage

The geometry can be selected above the target \(k_0\asymp N/\beta^2\). If \(k_0=o(N/\sqrt{\log N})\), the expected average off-diagonal selected row cost is \(O(k_0\sqrt{\log N}/N)\). Choose a deletion threshold \(\eta_N\to0\) growing relative to this average. The same argument retains \((1-o(1))Nk_0\) links and all conclusions above. At \(k_0=cN/\sqrt{\log N}\) with sufficiently small fixed \(c>0\), choose a sufficiently small fixed threshold \(\eta>0\); the expected deletion fraction is at most \(C c/\eta\), and with \(c/\eta\) small one deterministically retains a fixed positive fraction of links and of good clocks. The one-link compact inverses, positive oriented Pfaffian, Dobrushin gap and thermal-bump Stein margin all survive if \(\eta\) is chosen small enough once. This gives \(M\gtrsim N^2/\sqrt{\log N}\) active original links but still leaves almost all gauge links frozen; no claim of a partition of the ambient measure or of dominance. For the original \(k_0=N/\beta^2\), the stronger \(1-o(1)\) good-clock conclusion remains.
