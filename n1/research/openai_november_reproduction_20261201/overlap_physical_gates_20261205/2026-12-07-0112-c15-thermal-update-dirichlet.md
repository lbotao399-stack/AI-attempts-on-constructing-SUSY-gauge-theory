# C15: native full-collar thermal-increment Dirichlet bound with a spatial gradient

Keep the exact positive all-good full-mixed terminal Pfaffian/Wilson–Haar law at fixed width, with AP fermions and periodic gauge density. Let \(Q_{\rm fine}(x)\) be the fine overlap index density, \(\widetilde m(x)\) the embedded terminal gauge density from the exact physical projection identity, and \(d=\widetilde m-Q_{\rm fine}\). All three have the same normalization as their definitions in draft #268. For a real or complex fine spatial-temporal site test f, and \(A_f=\sum_x f(x)q(x)\) with q any of these three densities, let \(\mathcal E_{\rm HB}\) be the reversible rate-one-per-link heat-bath Dirichlet form, using each exact normalized one-link conditional of the native law. Then
\[
 \mathcal E_{\rm HB}(A_f)\le C(1+\beta)^{-2}
       \sum_{e=\langle x,y\rangle}|f_x-f_y|^2 .
\]
No sparse chart, identity exterior, or topology mixing is assumed. This is a bound on physical-law conditional updates, not directly a variance estimate for the full law.

**Local change is a divergence.** The fine spectral sign projection and the embedded fixed-width terminal particle–hole projection are both Hermitian projections with locality and parameter-independent spectral inverse bounds on the admitted collar. Harmless fixed background diagonal projection and trace normalization may be dropped when differentiating. Change only one fundamental link \(\ell\) in its connected admissible hard-cap fiber. The shortest quaternion geodesic between two admissible links stays in the fiber: the touching plaquette restrictions are spherical caps with strictly positive thresholds, hence each and their intersection is geodesically convex. With unit-speed link derivative and projection P, use
\[
 \dot P=[B,P],\quad B=[\dot P,P],\qquad
 \dot q(x)=\sum_y j_\ell(x,y),\quad
 j_\ell(x,y)=c_{\rm tr}\operatorname{Tr}
       (B_{xy}P_{yx}-P_{xy}B_{yx}).
\]
The pair current is antisymmetric and real. The link derivative bound needed here is, in any fixed gauge,
\[
 |j_\ell(x,y)|\le C e^{-a d(x,y)} e^{-a d(x,\ell)}
                      \sum_i e^{-a d(x,i)}\|\operatorname{Ad} U_i-I\|_{\rm F}.
\]
Indeed, each differentiated Wilson sign resolvent has one bounded finite-range link insertion between two gapped resolvents, and every link derivative of a literal fixed-width transport or projector has supported bounded factors. Terminal inverse derivatives similarly retain their original local transported terms and gapped inverse. Every ordered kernel product contributing to the pair trace traverses x, y and the differentiated link \(\ell\); convolution and weakening the exponent yield both anchors. At the flat configuration, the one derivative inserts exactly one antisymmetric adjoint generator and all other color matrices are scalar, so its trace is zero. To compare the actual differentiated products to flat, telescope the colored factors before tracing. Each undifferentiated factor difference has one link deviation: for a Wilson sign factor use its exact endpoint resolvent difference, for a literal finite transport telescope the product, and for terminal inverses use the endpoint inverse identity. The differentiated factor difference also introduces one deviation. For example \((\partial_\ell H)_U-(\partial_\ell H)_0\) is a bounded link insertion times \(L_\ell-I\) or its transpose; \(R_U(\partial H)_UR_U-R_0(\partial H)_0R_0\) is the sum of the two resolvent differences and this insertion difference. The analogous fixed-width covariance/terminal projector expansion may be obtained by any finite projected representation of the exactly localized terminal \(\Pi_T\). Thus every surviving term has one distinguished deviation at i and one link derivative at \(\ell\), and an exponential chain through x,y,i,\(\ell\) after all free internal positions and, where used, resolvent parameters are summed. This proves the stated bound without a small-norm hypothesis relative to identity or any interpolation to a potentially inadmissible gauge field.

**True thermal update.** For each x use an x-centered fixed local gauge at the original U by coordinate-tree transports in a box of size \(N/8\), as in the full-collar intrinsic comparison. At U the weighted sum of squared link deviations is at most
\[
 C[E_x(U)+e^{-a'N}],\qquad E_x(U)=\sum_p e^{-a'd(x,p)}e_p(U).
\]
This follows from local plaquette disk fillings with polynomial area and exponential weighted summation; the far arbitrary frame costs only the indicated tail. Fix this same gauge on the entire one-link update to \(U'\), so no derivative of the gauge choice is introduced. At intermediate arclength v the only changed link deviation grows by \(C v\). Weighted Cauchy–Schwarz on the link-deviation bound and integration give, for \(\delta=d_{\mathrm{SU(2)}}(U_\ell,U'_\ell)\),
\[
 |\Delta_\ell j_{\rm path}(x,y)|
 \le C e^{-a d(x,y)}e^{-a d(x,\ell)}\delta
        [E_x(U)^{1/2}+\delta+e^{-a'N/2}],
\]
where \(\Delta_\ell j_{\rm path}\) denotes the integrated instantaneous current above. The exact difference in q is its divergence. Let U and \(U'\) be conditionally independent draws with the original positive terminal Pf probability at the fixed exterior. Conditional moments of the distance from the constrained fiber minimizer \(u_*\) satisfy \(\mathbb E[d^{2k}(U_\ell,u_*)\mid\mathrm{outside}]\le C_k(1+\beta)^{-k}\), by the exact hard-fiber convexity and bounded one-link Pf ratio. Consequently \(\mathbb E\delta^4\le C(1+\beta)^{-2}\). For untouched p the plaquette action is exterior measurable and \(\mathbb E[\delta^2e_p(U)]\le C (1+\beta)^{-1}\mathbb E e_p(U)\). For touching p, use \(e_p(U)\le 2e_p(u_*)+C d^2(U_\ell,u_*)\) and \(e_p(u_*)\le 2e_p(U)+C d^2(U_\ell,u_*)\), the triangle inequality for the quaternion chord underlying \(e_p\), and Cauchy–Schwarz with the conditional fourth moments. Thus
\[
 \mathbb E[\delta^2 e_p(U)]\le
 C(1+\beta)^{-1}\mathbb E e_p(U)+C(1+\beta)^{-2}
 \le C(1+\beta)^{-2}
\]
on the actual law, using the matched Haar exponents' true plaquette mean at \(\beta=4\log N\). Weighted summation implies the integrated update-current L² bound \(C(1+\beta)^{-1}e^{-a d(x,y)}e^{-a d(x,\ell)}\) (absorb the exponential cutoff tail on this trajectory).

**Schur and direction of inference.** For each unordered pair route the difference \(f_x-f_y\) along a chosen shortest coordinate path. Minkowski and the preceding bound give per-link \(\|\Delta_\ell A_f\|_2\le C(1+\beta)^{-1}\sum_e e^{-c d(e,\ell)}|\nabla_e f|\): if that path passes through e, \(d(e,\ell)\le d(x,\ell)+d(x,y)\); use part of the exponential for this, and sum over possible x,y in length-polynomial shells via the remaining exponential. The kernel in e and \(\ell\) has bounded row and column sums. Squaring and summing, \(\mathcal E_{\rm HB}(A_f)=\frac12\sum_\ell\mathbb E|\Delta_\ell A_f|^2\) proves the displayed claim. This gives a new *pointwise dynamical* infrared estimate without any static covariance assumption. For the stationary exact heat-bath process, spectral calculus of the reversible generator gives \(\mathbb E|A_f(U_t)-A_f(U_0)|^2\le2t\mathcal E_{\rm HB}(A_f)\), since \(1-e^{-t\lambda}\le t\lambda\). In particular, with unnormalized Fourier modes on volume V,
\[
 V^{-1}\mathbb E|\widehat q_t(k)-\widehat q_0(k)|^2
 \le Ct(1+\beta)^{-2}\,4\sum_i\sin^2(k_i/2).
\]
This includes exact frozen zero mode for both endpoint densities and their difference. A genuine sector mixing or other static covariance estimate would be needed to turn the Dirichlet bound into an equilibrium variance statement, and even an ergodic within-sector bound leaves sector-conditional means to be handled. This neither proves full gauge-mixture covariance nor ambient C15 or score gain.
