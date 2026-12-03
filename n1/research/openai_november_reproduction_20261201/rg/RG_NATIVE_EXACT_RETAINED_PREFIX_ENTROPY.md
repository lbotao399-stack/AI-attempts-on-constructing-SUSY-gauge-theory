# Exact retained-prefix information for one native marked RG corridor

The fixed-good-fiber clustering estimate applies to a genuine sequence of nested coarse reads, not only to an abstract sequence of transition kernels. Work on the same positive, compact, product conditional fiber of the original AP near-pole law as in the [active-mark estimate](RG_NATIVE_ACTIVE_MARK_OVERLAP.md) and [conditional clustering](RG_NATIVE_MARK_CLUSTERING_AND_ENTROPY.md). Use the actual Wilson centers and stiffness \(s_i\asymp\beta\), plaquette-disjoint ordered pivots \(e_i\) with line spacing \(K\to\infty,\ K=o(\beta)\), the same AP seam, and bounded nonnegative true onsite strength \(u_x\) at deterministic sites. Fix the same exterior and common face tilt if used. The good-fiber accretive and site Green estimates are those of the input; the final statement does not assert an unrestricted positive Pfaffian.

Let \(p_0,p_1\) be the original unmarked/source-tilted AP Pfaffians on the fiber and \(g=\log(p_1/p_0)\). For \(0\le t\le1\) set \(\nu_t\propto(\prod_j W_j)p_0e^{tg}\), where \(W_j\) are the exterior-fixed Wilson weights. Select any ordering of the pivots (in particular contiguous ordered blocks); let \(m_{t,i}(v\mid\mathfrak p)\) be the genuine marginal law of \(U_i=v\) given its prefix \(\mathfrak p=U_{<i}\), integrating all remaining future pivots against the same \(\nu_t\). It is important that this is a marginal of the entire source-dependent original corridor, not an independently normalized one-coordinate reference. Set \(H_t=\log p_0+tg\) and, for a fixed unit tangent at \(v\), let \(\partial_i\) differentiate in its direction. Exact differentiation after integrating the future gives
\[
 \partial_i\log m_{t,i}(v\mid\mathfrak p)
 =\partial_i\log W_i(v)+\mathbb E_{t,>i\mid\mathfrak p,v}\partial_i H_t.
\]
The conditional normalization over \(v\) is independent of \(v\), so it contributes no derivative. The functions are smooth and bounded on the given compact positive fiber, and the formula retains the original exterior and all future Pfaffian dependence. In particular the non-Wilson logarithmic derivative is bounded by a constant uniformly in prefix, since the one-link site Green bound gives \(|\partial_iH_t|\le C\). Thus \(m_{t,i}\), after normalization, is between constant multiples of the one-link Wilson law (integrate this derivative on the uniformly bounded coordinate domains). Its second moment about the original staple center is \(O(\beta^{-1})\), uniformly.

The actual marginal score for the likelihood ratio has localized oscillations. More precisely, write
\[
 h_i(v\mid\mathfrak p)=\log \frac{m_{1,i}(v\mid\mathfrak p)}{m_{0,i}(v\mid\mathfrak p)},\qquad
 b_i=\sum_x |u_x| e^{-\alpha d(x,e_i)/\beta}.
\]
For fixed \(0<\alpha<c\) one has \(\operatorname{Lip}_v h_i\le C b_i\), uniformly in every actual prefix. To prove it, differentiate the displayed marginal derivative in \(t\):
\[
 \partial_t\partial_i \log m_{t,i}
 =\mathbb E_{t,>i\mid\mathfrak p,v}\partial_i g
  +\operatorname{Cov}_{t,>i\mid\mathfrak p,v}(g,\partial_i H_t).
\]
The first term is at most \(C\sum_x|u_x|e^{-2c d(x,e_i)/\beta}\) by the same true-source inverse identity as the active-overlap proof, with distance zero allowed. In the second term apply the entrywise conditional Poisson estimate on the remaining variables, with
\[
 \delta_jg\le C\sum_x |u_x|e^{-2c d(x,e_j)/\beta},\qquad
 \delta_k(\partial_iH_t)\le C e^{-2c d(e_i,e_k)/\beta}.
\]
The latter is the original two-Green-leg mixed Hessian; the Wilson weight has no mixed coordinate derivative. For each \(x\) insert the factor \(e^{\alpha d(x,e_i)/\beta}\) by triangle inequality through \(x,e_j,e_k,e_i\). The weighted influence inverse is bounded on \(\ell^2\), since weighted row and column sums are \(O(K^{-1})\), also on the restricted future set. The two weighted profiles each have \(\ell^2\) norm at most \(C(1+\beta/K)^{1/2}\), using the same nonwrapping line shell bound. The covariance is therefore at most \(C(\beta^{-1}+K^{-1})b_i\). Integrate \(t\) to obtain the stated bound. The argument also applies to arbitrarily chosen deterministic prefixes: only an original subset has been conditioned on and then removed from the influence matrix.

## Actual nested law and signed normalization interface

Interpolate next between \(m_{0,i},m_{1,i}\) by the positive one-link normalized density \(m_{\theta,i}^\ast\propto e^{\theta h_i}m_{0,i}\), holding the actual prefix fixed. Both endpoint densities, and therefore all interpolants, are comparable to \(W_i\) with uniform constants; this interpolant need not coincide with \(m_{t,i}\). Conditional variance of \(h_i\) is at most \(C b_i^2/\beta\), by subtracting its value at the staple center. The exact log-partition integration gives each directional conditional KL divergence at most \(C b_i^2/\beta\). The actual successive conditional densities are precisely \(m_{0,i},m_{1,i}\), hence at every prefix length \(l\), by the ordinary finite-product chain rule,
\[
 \max\{D(\nu_{1,\le l}\Vert\nu_{0,\le l}),D(\nu_{0,\le l}\Vert\nu_{1,\le l})\}
 \le \frac C\beta\sum_{i\le l} b_i^2.
\]
These costs are local to the revealed coordinates even though all unobserved future variables and their Pfaffian dependence were integrated before the conditional scores were evaluated. The one-coordinate Schwarz/budget argument is uniform, with no arbitrary repeated choice of complements at different stages.

Choose the actual ordered blocks along this corridor, and for each block form its true unmodified ordered residual word, action-drop sums, and any other common measurable retained reads of the same prefix. Products at every prescribed nested merger of these blocks are functions of this **same** collection; use the actual cumulative ordered products, with the same exterior compensator at both source strengths if using one. Simultaneously pushing forward to the entire nested history through block \(l\) gives the same KL bound by data processing, and hence total variation at most \(C[\beta^{-1}\sum_{i\le l}b_i^2]^{1/2}\). Disintegrating this joint pushforward supplies its actual coarse transition kernels. In particular the chain-sum of their expected one-step entropies has precisely that bound; this does not assert a pointwise conditional bound after forgetting old fine variables (which can change the tilted posterior). It also does not manufacture a local Markov state for the coarse law. For bounded source sites with longitudinal separation \(\Omega(\beta K)\), profile overlap gives total \(O(|S|/K)\); prefixes far from all sources have exponentially smaller costs. Unlike repeating separately anchored endpoints, this estimates the joint filtration actually generated by the ordered original pivots with future weights kept.

At the signed physical interface, apply the fixed-fiber assertion only on the common good exterior. Keep the exact tilted marginal normalization \(Z_{\mathbf u}(E)\) on these exteriors, not the untilted one: the “hybrid” comparee is the original source-tilted good exterior followed by the untilted original conditional pivot law on that very exterior. Integrating the uniform conditional comparison then compares the actual tilted good history against this hybrid without changing its exterior or AP vacuum weights. The existing raw excluded estimates transfer bounded marked tests in the original signed normalization, provided their previously proved bad estimates for the chosen support size apply. No bound on relative entropy of the entire signed law, or on the change \(Z_{\mathbf u}(E)/Z_{\mathbf0}(E)\) across exteriors, is inferred. The result is a true same-corridor nested-history supplier, with no critical tuning, multi-direction sign or X2/Ward closure.


## From the same retained likelihood to a native normalized marked \(L^2\) comparison

If \(\sup_i b_i\le B\) uniformly (e.g. bounded source strengths and separation \(\Omega(\beta K)\)), keep the **same** next-step conditional likelihood \(L_i=\exp h_i\) and allow its geometric interpolation on the slightly extended range \(0\le\theta\le 2\). On \([1,2]\) the density is now proportional to \(m_{0,i}\exp(\theta h_i)\), which is still comparable to the same Wilson law: \(\operatorname{osc}h_i\le Cb_i\le CB\), and any scalar in \(h_i\) cancels on normalization. Thus the conditional log-partition \(\phi_i(\theta)=\log\mathbb E_{m_{0,i}}\exp(\theta h_i)\), with \(\phi_i(0)=\phi_i(1)=0\), has \(\phi_i''(\theta)\le C_B b_i^2/\beta\) throughout. Integrate \(\phi_i''\) over two unit intervals to obtain
\[
 \mathbb E_{m_{0,i}}[L_i^2\mid\mathfrak p]\le
 \exp(C_B b_i^2/\beta).
\]
The same statement holds direction-reversed. Let \(L_{\le l}=d\nu_{1,\le l}/d\nu_{0,\le l}\). Iterated conditioning under the original untilted law rather than any independent-product replacement gives
\[
 \mathbb E_{\nu_{0,\le l}}[L_{\le l}^2]
 =\mathbb E_{\nu_{0,\le l}}\prod_{i\le l}L_i^2
 \le \exp(C_B\beta^{-1}\textstyle\sum_{i\le l}b_i^2).
\]
For the actual full retained history \(Y_{\le l}\) the exact likelihood is \(\mathbb E_{\nu_0}[L_{\le l}\mid Y_{\le l}]\); Jensen transfers the same bound to the coarse law. In particular any square-integrable real readout \(F\) of the actual prefix (including signed \(F\)) obeys
\[
 |\mathbb E_{\nu_1}F-\mathbb E_{\nu_0}F|
 \le \sqrt{\operatorname{Var}_{\nu_0}F}
 \sqrt{\exp(C_B\beta^{-1}\sum_{i\le l}b_i^2)-1}.
\]
This comparison uses its native conditional variance, not a sup-norm replacement; on a common exterior it can be used with the original mass-tilted exterior normalization as above, and conditional Cauchy–Schwarz there can integrate such marked errors. The marked claim requires the relevant variance and original signed normalizer to be maintained; it does not show that the variance scale matches a tiny signed Ward mean or that unbounded test errors on the exceptional complement are negligible.


## Actual retained information and matter derivative

One also gets the single-source derivative at each strength without passing from two nearby finite differences. For an onsite strength \(u_x\) give the same fiber law its true derivative \(s_{x,i}=\partial_{u_x}\log m_{\mathbf u,i}(U_i\mid\mathfrak p)\). Replace \(g\) in the exact differentiated conditional score formula by \(M_x=\partial_{u_x}\log p_{\mathbf u}\); the same one- and two-Green-leg profile estimates give \(\operatorname{Lip}_{v}(s_{x,i})\le C e^{-\alpha d(x,e_i)/\beta}\). Its conditional mean is zero by differentiating the genuine normalized kernel. Thus the score of the full fine prefix is the sum of these martingale differences. Cross terms at different \(i\) vanish exactly, for pairs of source scores as well. Its Fisher-information entry between two onsite marks is bounded in magnitude by
\[
 \frac C\beta\sum_{i\le l} e^{-\alpha[d(x,e_i)+d(y,e_i)]/\beta}
 \le \frac{C}{K}e^{-\alpha' d(x,y)/\beta}
 \qquad(0<\alpha'<\alpha).
\]
The last step uses the triangle inequality and the line shell bound; replacing the full sum by the prefix retains its geometric localization. For a retained readout \(F\) independent of the explicit strength at fixed fine links, its exact response is covariance against this score. Consequently
\[
 |\partial_{u_x}\mathbb E_{\nu_{\mathbf u}}F|
 \le \sqrt{\operatorname{Var}_{\nu_{\mathbf u}}F}\,
 \left(\frac C\beta\sum_{i\le l}e^{-2\alpha d(x,e_i)/\beta}\right)^{1/2}.
\]
The score of any strength-independent coarse pushforward is the conditional expectation of the fine score given that coarse history, so its diagonal Fisher bound survives. The entrywise exponential cross-information assertion above is for the fine prefix; a general coarse projection can couple formerly orthogonal scores and is not claimed to preserve that off-diagonal bound. Explicit source dependence of a retained mark contributes its ordinary derivative separately. These are fixed original good-fiber response estimates; no exterior log-slope is set to zero.
