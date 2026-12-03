# Near-pole marked heat control by native conditional covariance

Continue the [native same-history heat comparison](RG_NATIVE_DENSE_RESIDUAL_HEAT_CONTACT.md) on the fixed good dense-staple exterior, with \(m=-.48/\beta\) and \(J\le c_0\beta\) for fixed sufficiently small \(c_0\). The pivots are plaquette-disjoint, and all other links and staple centers are frozen. Write the ordered path \(H=A_0V_1A_1\cdots V_JA_J\) with \(V_i=U_i^{\pm1}\); its anchor \(H_*\) replaces each \(V_i\) by its staple maximizer \(V_i^*\). If \(P_i^*\) is the frozen anchor prefix just before the \(i\)-th pivot, the exact residual word is
\[
 HH_*^{-1}=\prod_i P_i^*(V_i(V_i^*)^{-1})(P_i^*)^{-1}.
\]
The predictable compensation in the heat estimate conditions on the original prefix of these residuals. The positive full native AP Pfaffian and the site Green bounds are those of the same good compact fiber.

## Covariance from the actual one-coordinate updates

For a Lipschitz test on pivot \(i\), differentiation of its conditional expectation with respect to \(j\ne i\) gives covariance with \(\partial_j\log\operatorname{Pf}\), because the Wilson law on \(i\) has an exterior-fixed center and no shared active plaquettes. Subtract both values at the fixed center of \(i\) inside the covariance estimate. Its conditional angular second moment is \(O(\beta^{-1})\), and the mixed log-Pfaffian Hessian decreases like \(e^{-2c d(i,j)/\beta}\). Consequently the conditional Wasserstein influence matrix satisfies
\[
 C_{ij}\le C\beta^{-1}e^{-2c d(i,j)/\beta},\qquad C_{ii}=0.
\]
The row and column sums are below \(1/2\) by choosing \(c_0\) small. The same bound holds after fixing any original prefix.

For the remaining \(n\) variables let \(P_i\) be conditional averaging in the original native measure, and \(Q=n^{-1}\sum_iP_i\). If \(\delta g\) lists coordinate Lipschitz seminorms, then \(\delta(Qg)\le[(1-1/n)I+C^\mathsf{T}/n]\delta g\) by the conditional estimate and the variation of the integrand in unchanged coordinates. Compact diameters and the sum of those seminorms bound the oscillation, hence \(Q^k(g-Eg)\) tends uniformly to zero. The Poisson sum \(h=n^{-1}\sum_{k\ge0}Q^k(g-Eg)\) satisfies \(\sum_i(I-P_i)h=g-Eg\), with \(\delta h\le(I-C^\mathsf{T})^{-1}\delta g\). Conditional centering and Cauchy–Schwarz therefore give
\[
 |\operatorname{Cov}(f,g)|\le (C'/\beta)\,\delta f\cdot(I-C^\mathsf{T})^{-1}\delta g .
\]
This can be applied componentwise to the fixed-dimensional derivative and Wick tensors; no pure Wilson independence assumption is made.

## Separated pin consequence

For a fixed-degree ordered Wick mark \(M\) using only exterior pin coefficients, let \(b_j\) bound its same-pivot derivatives through order three and its Lipschitz seminorm at \(j\). Differentiating the full inverse gives \(\partial_jG=-G(\partial_jD)G\); higher same-site insertions retain the two endpoint legs, so \(b_j\) can be taken of order a sum of \(e^{-c(d(x,j)+d(y,j))/\beta}\) over the actual pin pairs with their source norms and spatial summations. Let \(M_i^0\) have pivot \(i\) centered and \(g_i=\nabla_i\log\operatorname{Pf}|_{\text{center }i}\). The native Hessian bound gives \(\delta_jg_i\le C e^{-2c d(i,j)/\beta}\). On the original unrevealed-prefix conditional law the covariance contact is therefore at most \(C\beta^{-1}\sum_{j>i} b_j\). Summing with heat steps \(s_i^{-1}=O(\beta^{-1})\), the direct and covariance contacts total \(O(\beta^{-1}\sum_j b_j)\).

To obtain the analogous small remainder, subtract \(M_*\), the same mark evaluated at all fixed centers. The remainder has sup norm and every relevant coordinate \(C^3\) norm bounded by \(C\sum_j b_j\). Apply marked heat telescoping to this remainder and the scalar heat result to the constant \(M_*\); the scalar comparison also controls the subtraction of \(EM\). For \(T=\sum_i s_i^{-1}\) this gives
\[
 \begin{aligned}
 |\operatorname{Cov}(M,f(\widehat H_J))|&\le C\beta^{-1}\Big(\sum_j b_j\Big)\|f\|_{C^4},\\
 |E[M f(\widehat H_J)]-EM\,(e^{T\Delta/2}f)(1)|&
 \le C\left[|EM|J\beta^{-2}+\beta^{-1}\sum_j b_j\right]\|f\|_{C^4}.
 \end{aligned}
\]
All expectations here are on the same original good exterior. If physical source sheets stay distance of order \(N\) from every pivot of the active square, the additive bound is exponentially small in \(N/\beta\), with the original explicit polynomial spatial sum factors. This is absolute control, not relative to a possibly smaller signed current. The exterior-averaged signed Ward lower bound, prefix-dependent marks, heavy endpoint and compatible critical mass history are not addressed.

## Longer heat times with a directly computable subtraction

On the middle of each side keep a pivot every \(K\) bonds, with \(K\) above a fixed large constant and \(K=o(\beta)\). The retained transverse-volume proof is unchanged even for side lengths greater than \(\beta\): the cubes remain disjoint, \(\ell=o(N)\), and their inverse-volume expense is \(o(\beta^{-1})\). The upper scale in the uncompensated construction was for a vanishing path-to-anchor error, not positivity. On each straight side the distance from any fixed pivot is bounded below by distance in that side's coordinate, so
\[
 \sup_i\sum_{j\ne i}e^{-2c d(i,j)/\beta}\le C(1+\beta/K)
\]
and likewise for columns. Thus the native conditional covariance proof still applies, even at \(J=O(\beta\log\beta)\), with heat time of order \(\log\beta\).

There is a useful alternative to computing all predictable conditional drifts. Set \(g_i^*\) to the actual full AP log-Pfaffian derivative with all pivots set to their fixed staple centers, and \(m_i^*=g_i^*/s_i\). The first and second derivatives of \(g_i\) in \(j\ne i\) both retain the two off-diagonal site Green factors, by the finite-rank formulas; mixed Wilson derivatives of separate links vanish. The one-coordinate weak comparison in the [native staple action lemma](RG_NATIVE_STAPLE_ACTION_DROP_AND_WEAK_COMPARISON.md), applied telescopically, gives \(|Eg_i-g_i^*|\le C(\beta^{-1}+K^{-1})\). The conditional covariance estimate using the two row/column bounds gives
\[
 \operatorname{Var}(g_i)\le C\beta^{-1}\sum_{j\ne i} e^{-4c d(i,j)/\beta}\le C/K.
\]
The operator \((I-C^\mathsf{T})^{-1}\) has bounded \(\ell^2\) norm by its row and column contraction. The predictable drift thus differs in mean from \(m_i^*\) by \(O((\beta\sqrt K)^{-1}+\beta^{-2})\), by conditional Jensen and the original first-moment expansion. Unitary path telescoping bounds the error in replacing all predictable drifts by \(m_i^*\) by \(O(J/(\beta\sqrt K)+J/\beta^2)\) times the Lipschitz norm of the test. The resulting compensation uses one directly specified all-center inverse, with no conditional-expectation oracle.

For the fixed-exterior compensation the product test \(F=f(\prod e^{-m_i^*}h_i)\) is uniformly Lipschitz in each pivot with constant \(\operatorname{Lip}(f)\). The native covariance estimate directly gives \(|\operatorname{Cov}(M,F)|\le C\beta^{-1}(\sum b_j)\operatorname{Lip}(f)\). Thus
\[
 |E[MF]-EM\,(e^{T\Delta/2}f)(1)|\le
 C\left[|EM|\left(\frac{J}{\beta^2}+\frac{J}{\beta\sqrt K}\right)+\frac{\sum b_j}{\beta}\right]\|f\|_{C^4}.
\]
The subtraction in this marked comparison is held fixed from the vacuum. Varying the subtraction with the source would require its derivative as a separate contact.

For example take \(K=\lceil\beta^\kappa\rceil\), \(0<\kappa<1\), \(J=\lfloor a\beta\log\beta\rfloor\), and \(\ell\) of order \(JK\). At fixed spin \(j\) and \(2a j(j+1)/3<\kappa/2\), multiplying the anchored character test by \(e^{2j(j+1)T}\) still gives vanishing conditional unmarked error as \(\beta\to\infty\): \(T\le(a/3)\log\beta\) and the error before this factor is \(O(\log\beta/\sqrt K)\). Remote Wick contacts remain absolutely suppressed after this polynomial amplification. This gives a directly computable same-history scale comparison at diverging heat time, not concentration of the anchors or control of a signed scalar with unknown normalization.
