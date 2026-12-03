# Spatial clustering of marked responses on one original near-pole active RG corridor

Use the good compact product fiber, physical AP Pfaffian, actual ordered pivots of spacing \(K\to\infty,\ K=o(\beta)\), and bounded nonnegative onsite sources of the [active-mark overlap estimate](RG_NATIVE_ACTIVE_MARK_OVERLAP.md). The Wilson stiffnesses are \(s_i\asymp\beta\), the operator remains uniformly accretive with the same site Green envelope \(C e^{-c d/\beta}\), and distinct pivots share no Wilson plaquette. Exterior, selected face stiffnesses when present, and all frozen source clocks are fixed together. This note adds a locality statement for the physical conditional normalizer, and a history-composition estimate; it does not make the exceptional complement positive.

Let \(Z_{\mathbf u}\) be the original conditional positive normalizer of \(D_{\mathbf u}=D+\sum_x u_xP_x\), and \(M_x=\partial_{u_x}\log p_{\mathbf u}=\frac12\operatorname{ReTr}(P_xD_{\mathbf u}^{-1})\). On the same conditional law \(\nu_{\mathbf u}\),
\[
\partial_{u_y}\partial_{u_x}\log Z_{\mathbf u}
=-\frac12\mathbb E_{\nu_{\mathbf u}}\operatorname{ReTr}
   (P_xD_{\mathbf u}^{-1}P_yD_{\mathbf u}^{-1})
+\operatorname{Cov}_{\nu_{\mathbf u}}(M_x,M_y).
\]
The contact/contraction term is at most \(C_U e^{-2cd(x,y)/\beta}\) in absolute value by the bounded finite ranks and the two Green legs. This term is retained, including at coincident marks. The covariance also retains both legs, with the stronger estimate
\[
 |\operatorname{Cov}_{\nu_{\mathbf u}}(M_x,M_y)|
 \le \frac{C_U}{K} e^{-\alpha d(x,y)/\beta}
 \quad (0<\alpha<c)
\]
uniformly on the good fiber and its original prefixes.

To prove this, use the established entrywise random-scan Poisson bound
\[
 |\operatorname{Cov}(f,g)|\le (C/\beta)
  \sum_{i,j}\delta_i f\,[(I-C_{\rm inf}^{\mathsf T})^{-1}]_{ij}\,\delta_j g .
\]
The influence entries satisfy \((C_{\rm inf})_{ij}\le C'\beta^{-1}e^{-2cd(e_i,e_j)/\beta}\) off-diagonal and vanish on the diagonal. Define \(C_\alpha\) by multiplying each entry by \(e^{\alpha d(e_i,e_j)/\beta}\). Its row and column sums are \(O(K^{-1})\) by straight pivot spacing. Indeed, a distance shell about a fixed pivot has at most \(C(1+\beta/K)\) points per radial step of length \(\beta\); the remaining exponential rate \(2c-\alpha>0\) is summable. Triangle inequality term by term on matrix paths in the Neumann series implies
\[
 e^{\alpha d(e_i,e_j)/\beta}
  [(I-C_{\rm inf}^{\mathsf T})^{-1}]_{ij}
 \le [(I-C_\alpha^{\mathsf T})^{-1}]_{ij}.
\]
Use distances between pivot representatives and absorb the fixed support diameter in constants. A second triangle inequality, now through \(x,e_i,e_j,y\), bounds the weighted covariance by the same \(\beta^{-1}\) times the product of the Euclidean norms of the two profiles \(e^{\alpha d(x,e_i)/\beta}\delta_iM_x\) and \(e^{\alpha d(y,e_j)/\beta}\delta_jM_y\), times a bounded resolvent norm. Each profile has squared norm at most \(C_U(1+\beta/K)\) by the original two-leg derivative \(\delta_iM_x\le C_Ue^{-2cd(x,e_i)/\beta}\); longitudinal projection gives the same shell count even for a site off the line. Hence the displayed rate.

Phrased directly in native response units, for any bounded rectangle \(0\le u_x\le U\),
\[
 \left|\log\frac{Z_{\mathbf u}}{Z_0}
 -\sum_{x\in S}\log\frac{Z_{u_x\mathbf 1_x}}{Z_0}\right|
 \le C_U\sum_{x<y}|u_xu_y|e^{-\alpha d(x,y)/\beta}.
\]
Indeed telescope the logarithm along one source at a time; compare each source increment to that at zero prior sources by integrating the mixed derivative for each previously switched-on source. No Wilson or Majorana factor is removed. Similarly the change in an actual onsite slope due to other sources is at most \(C_U\sum_{y\ne x}|u_y|e^{-\alpha d(x,y)/\beta}\). For the real signed first-order hopping mark \(L_e=\frac12\operatorname{ReTr}(K_eD_{\mathbf u}^{-1})\), differentiating \(\mathbb E_\nu L_e\) with respect to \(u_x\) gives a single two-leg inverse contact plus the same localized covariance; the explicit \(\partial_i K_e\) occurs only at the active bond itself and fits its distance-zero profile. The estimate is therefore in the actual positive \(Z_{\mathbf u}\) units, without dividing by a signed hopping mean or changing the sector. For \(O(\log\beta)\) fixed bounded onsite marks with longitudinal spacing \(\Omega(\beta K)\), the many-source log-normalizer defect is \(O(\log\beta\,e^{-c'K})\), since the number in each projected shell of width \(\Omega(\beta K)\) is bounded.

## Entropy comparison and sequential retained histories

On any one of these good fibers use the exact geometric interpolation \(\nu_t \propto e^{t g}\nu_0\), \(g=\log(p_{\mathbf u}/p_0)\), and write \(\phi(t)=\log\mathbb E_{\nu_0}e^{tg}\). The nonlinear fluctuation is controlled in normalized units:
\[
 \phi''(t)=\operatorname{Var}_{\nu_t}(g)
 \le V := C_U\beta^{-1}\sum_i\left(\sum_{x\in S}|u_x| e^{-2cd(x,e_i)/\beta}\right)^2 .
\]
Here the absolute strengths arise by integrating the localized derivative of each mass mark along the source segment; apply the original Poisson variance bound on the geometric interpolation, whose mixed Hessian is the convex combination of the two endpoint Hessians. In either direction the conditional relative entropy is at most \(V/2\): forward it is \(\int_0^1t\phi''(t)\,dt\), reverse \(\int_0^1(1-t)\phi''(t)\,dt\). The Hellinger affinity is \(\exp(\phi(1/2)-\phi(1)/2)\ge e^{-V/8}\), using \(\phi(0)=0\). Also, \(L=d\nu_1/d\nu_0\) gives \(\mathbb E_{\nu_0}L^{1/2}\ge e^{-V/8}\), so there is no density replacement or absolute Pfaffian in these inequalities.

For a sequence of genuinely admissible retained-history transition kernels, apply the relative entropy chain rule. Specifically if both processes start at the same law and at their common history coordinates the two next-kernel laws are the just-proved tilted and untilted good-fiber laws (or their common physical pushforward by the same block map), then
\[
 D(\mathbb P_{\mathbf u}\Vert\mathbb P_0)
 \le \frac12\sum_j\mathbb E_{\mathbb P_{\mathbf u}}V_j,\qquad
 \|\mathbb P_{\mathbf u}-\mathbb P_0\|_{\rm TV}
 \le \frac12\sqrt{\sum_j\mathbb E_{\mathbb P_{\mathbf u}}V_j}.
\]
Take conditional log likelihood increments, average under the original tilted history, and use Pinsker after summation. A common deterministic pushforward only decreases each entropy, by conditional Jensen. For successive fibers uniformly budgeted by \(V_j=O(K_j^{-1})\), this pays a square-root accumulation rather than summing individual TV errors. The source-tilted history, rather than an independent reference, supplies the expectation of every \(V_j\). Applicability to a new blocking construction requires identification of its true conditional kernels (including conditioning on future variables if needed); a sequence of unrelated conditional fibers is not an actual multiscale history.

The conditional Hessian and entropy statements concern the same genuinely admissible positive good fibers. Averaging different exteriors introduces extra covariance/log-normalizer effects, and the bad-set contribution is not controlled by the proof here. No canonical score or proof-gate closure.


## Local gauge-coupling/matter susceptibility, including overlap

The original selected face stiffness perturbation \(\exp(-\lambda_b V_b)\) has \(V_b=J_b^{-1/2}\sum_{i\in b}(y_i-3/2)\) and \(J_b\asymp\beta\), with \(y_i=\beta a_i(1-\cos\theta_i)\) using the fixed exterior staple centers. At fixed field neither \(V_b\) depends on the matter sources nor \(M_x,L_e\) depend explicitly on \(\lambda_b\). The exact conditional cross response is
\[
 \partial_{u_x}\partial_{\lambda_b}\log Z_{\mathbf u,\lambda}
 =-\operatorname{Cov}_{\mathbf u,\lambda}(V_b,M_x),\qquad
 \partial_{\lambda_b}\mathbb E_{\mathbf u,\lambda} L_e
 =-\operatorname{Cov}_{\mathbf u,\lambda}(V_b,L_e).
\]
These covariances are bounded by \(C_U K^{-1}e^{-\alpha d(x,b)/\beta}\) and the corresponding expression with \(e\), where \(d(x,b)=\min_{i\in b}d(x,e_i)\). The constants are uniform with the imposed bounded \(\lambda\) and source supports of the good-fiber comparison, including distance-zero overlap.

For the proof solve the existing heatbath Poisson equation with right-hand side \(M_x-\mathbb E M_x\). In its exact covariance pairing only indices \(i\in b\) remain, since \(V_b-P_iV_b=0\) otherwise. The conditional variance of \(V_b\) in such a pivot is at most \(C/J_b\): the conditional second moment of \(y_i\) is uniformly bounded from the original tilted radial estimates, with the Wilson stiffness adjusted by \(1+\lambda_b/\sqrt{J_b}\). For the Poisson solution its conditional variance is bounded by \(C\beta^{-1}(\delta_i h)^2\). Thus the exact pairing is bounded by \(C(\beta J_b)^{-1/2}\sum_{i\in b}\delta_i h\). Multiply \(\delta_i h\) by \(e^{\alpha d(x,e_i)/\beta}\); the influence resolvent is bounded entrywise by the previous weighted Neumann series, whose \(\ell^1\) norm is bounded by the weighted column sum. Since the input \(M_x\) profile has weighted \(\ell^1\) norm at most \(C_U(1+\beta/K)\), restriction to block \(b\) gives \(\sum_{i\in b}\delta_i h\le C_U(1+\beta/K)e^{-\alpha d(x,b)/\beta}\). This yields the \(K^{-1}\) rate, using \(J_b\asymp\beta\). The signed kinetic mark uses its own two-leg derivative profile exactly as before. This is a connected original-normalizer supplier on the selected blocks; full gauge-coupling retuning and exterior averaging are separate.
