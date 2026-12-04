# Native Ward annealing with a controlled incomplete refresh

Keep the original positive pure Wilson target, the full AP oriented Pfaffian/cofactor only in the raw marks, and every dropped plaquette in the likelihood. Start with the exact forest or tube proposal. Let \(D=\beta S_{\rm drop}\), \(L=\operatorname{osc}D\), and \(\mu_s\propto e^{-sD}\mu_0\). Thus \(\mu_1\) is the actual full pure Wilson law, not a magnitude-weighted fermion measure. Let \(K\) be the number of stages, \(h=1/K\), \(\mu_i=\mu_{ih}\), and \(\ell_i=d\mu_i/d\mu_{i-1}\). Put \(M=e^{hL}\), \(\delta_i=\mu_{i-1}(\ell_i^2)-1\). Then \(M^{-1}\le\ell_i\le M\).

Write \(F(s)=\log\mu_0(e^{-sD})\) for all real \(s\) (the lattice action is bounded). The exact adjacent overlap identities and telescoping convexity give
\[
 \log(1+\delta_i)=F((i+1)h)-2F(ih)+F((i-1)h),\qquad
 \sum_{i=1}^K\log(1+\delta_i)=F(1+h)-F(1)-F(h)+F(0)\le hL .
\]
This costs \(hL\), even though direct endpoint likelihood can have exponentially poor relative overlap. In particular \(\sum_i\delta_i\le M hL\), since \(1+\delta_i\le M\). No bound on individual physical plaquette covariance or mixing has been used.

## A path with native stationary, not necessarily independent, refresh

Draw \(X_0\) from \(\mu_0\). At stage \(i\), multiply by \(\ell_i(X_{i-1})\) and update \(X_{i-1}\) by a \(\mu_i\)-stationary Markov kernel to \(X_i\). (In practice use \(e^{-hD}\); the deterministic product of the true partition ratios converts it to normalized weights for this analysis.) Let \(W_i=\prod_{j\le i}\ell_j(X_{j-1})\). Its weighted first moment at the final field is exactly \(\mathbb E W_i G(X_i)=\mu_i(G)\), by stationarity. All original configurations, AP seams, and signed marks thus remain in the final ensemble. No stationarity of the *unweighted* path is assumed.

Suppose the adjoint kernel on \(L^2(\mu_i)\) contracts centered densities by \(r\), uniformly over the stages, and put \(a=rM^{3/2}<1\). Then
\[
 \mathbb EW_K^2\le \exp\!\left[\frac{1+a}{1-a}\,M hL\right].
\]
To prove this, write \(f_i\) for the density of the second-moment path measure \(\mathbb E W_i^2 1_{\{X_i\in\cdot\}}\) relative to \(\mu_i\). Exactly \(f_i=K_i^*(\ell_i f_{i-1})\) after moving one factor of \(\ell_i\) into the law. Let \(m_i=\mu_i(f_i),u_i=\|f_i-m_i\|_{2,\mu_i}\). The centered adjoint contraction and the bounds \(\operatorname{Var}_{\mu_{i-1}}(\ell_i^2)\le4M^2\delta_i\), \(\|\ell_i-\mu_i\ell_i\|_{2,\mu_i}\le\sqrt{M\delta_i}\) give
\[
 m_i\le(1+\delta_i)m_{i-1}+2M\sqrt{\delta_i}\,u_{i-1},\qquad
 u_i\le r\sqrt{M\delta_i}\,m_{i-1}+a u_{i-1}.
\]
The first variance follows from the independent-copy variance formula and the Lipschitz bound for \(x^2\) on \([0,M]\). The second uses \(\mu_i((\ell_i-1)^2)\le M\delta_i\); the inhomogeneous centered piece uses \(\mu_i(|\ell_i g|^2)\le M^3\mu_{i-1}(|g|^2)\). Start at \((m_0,u_0)=(1,0)\) and dominate both variables by the corresponding equalities with nonnegative coefficients; the resulting first scalar is nondecreasing. Iterating the second recurrence bounds the relative first-step increase by \(\delta_i+2a\sqrt{\delta_i}\sum_{j<i}a^{i-1-j}\sqrt{\delta_j}\). Use \(2\sqrt{\delta_i\delta_j}\le\delta_i+\delta_j\), sum, and apply the pressure bound.

If \(K\ge2L\) and \(r\le1/4\), this is an absolute constant bound on the relative second moment. Here \(L\le12\beta N^4\) on the ordinary \(N^4\) Wilson torus, so the stage count is polynomial; the assertion does **not** bound the cost of achieving \(r\le1/4\) for actual native heat-bath sweeps at these parameters. With exact equilibrium refresh, \(r=0\) and the sharper equality \(\log \mathbb EW_K^2=\sum_i\log(1+\delta_i)\le hL\) holds. Mere stationarity is insufficient: the identity kernel leaves a direct endpoint-likelihood sample and can have the proven exponential overlap obstruction. Reversibility is sufficient but not necessary for the assumed adjoint contraction.

For a real signed raw mark \(G\) (including the vacuum) the same path is unbiased in actual pure-Wilson units and
\[
 \mathbb E[W_K^2 G(X_K)^2]\le m_K\,\mu_K(G^2)+u_K\,\mu_K(G^4)^{1/2}.
\]
This separates gauge overlap from fermion/sign or propagated variance. A stronger final refresh may be applied without changing the first moment and decreases \(u_K\) by its adjoint contraction. For normalized AP readings still estimate the true original integrated oriented vacuum and the marked numerator, and use distinct histories for Ward products. This removes the one-shot positive likelihood obstruction **conditional on quantitative bridge refresh**; no heavy sign, spectral gaps for native updates, or canonical score follows.

[Exact finite transfer and overlap replay](check_ward_native_annealed_overlap.mjs).
