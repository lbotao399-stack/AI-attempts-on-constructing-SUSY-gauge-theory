# X3 cold-frame marked transfer without a leading diagnostic-Pfaffian ratio
Dec 6, 2026 03:42 UTC. Original marked norm in leading term; q_sigma retained in the exponentially damped Taylor remainder. No score claim.

Freeze the exterior of the two selected spatial links at one marked endpoint, or four selected links at two time-separated marked endpoints with no cross-incidence. Use independent imaginary coordinates of their target fundamental plaquettes, in their unique positive-trace chart. Their dimension d is respectively 6 or 12. For a fixed D write \(A_D=\{E_{\rm loc}\le D/\beta\}\), with \(E_{\rm loc}\) the sum of the distinct affected plaquettes and unchanged collar factors factored out only algebraically. Put \(r=\beta^{-1/2}\). The preceding native tube calculation gives conditional Haar bound
\[
 {\rm Haar}(A_D\cap B_a)\le C_D r^d\,g_\beta(a),
\]
where \(B_a=\{\Delta\le a\}\) and \(g_\beta=\min(1,\beta^2 a)\) at one endpoint, and \(B_a=\{\Delta_x\Delta_y\le a\}\) and \(g_\beta=\min(1,s[1+\log_+(1/s)])\), \(s=\beta^4a\), at isolated two endpoints. The bound keeps both independent link Haar charts; it does not introduce distributional independence under the true marked law.

## Local polynomial inequality, including the actual weighted remainder
Suppose \(A_D\) nonempty. Choose a first enlarged cell \(A_{D_1}\). The small-ball construction at any cold reference ensures \({\rm Haar}(A_{D_1})\ge c_Dr^d\). For each base V in \(A_{D_1}\) the whole target \(A_D\) fits in an imaginary-coordinate cube \(Q_V\) centered at V, of half-width \(R_Dr\), since each target face coordinate is \(O_D(r)\). Choose \(D_2>D_1\) fixed so every \(Q_V\subset A_{D_2}\): triangle inequality gives an \(O_D(r)\) increase in each affected face angle and hence \(O_D(r^2)\) energy change. For all sufficiently large beta the entire cube remains in the original hard donor gap, every affected smooth collar factor is positive and uniformly comparable, and \(W(U)/W(U')\) is bounded for all U,U' in the union of these cells. If an unaffected collar factor vanishes, the section contributes zero. Haar volume in \(Q_V\) is equivalent to Euclidean volume with fixed constants.

Analytically continue the exact target-link chart about V on a polydisc of radius \(\eta_V\) in each of the d coordinates. The complex link unit constraint is imposed by the analytic branch of \(\sqrt{1-u\cdot u}\), not a complex norm; use the exact analytic overlap Riesz contour and true terminal continuation \(Q(z)^\star=Q(\bar z)^*\). All moving literal rows are continued with their contractions. Let \(H_V=q_\sigma(V) B_{\rm src}(V)\) bound the sup of the original raw signed n on this polydisc via the contraction/Cauchy supplier; in particular retain all original \(t(Q^*\delta Q+\delta Q^\star Q+\delta Q^\star\delta Q)\) contacts and row factors in \(B_{\rm src}\). For a uniformly available \(\eta=\inf_V\eta_V>0\), Cauchy Taylor coefficients for total degree ≤K produce polynomial p with
\[
 \sup_{Q_V}|n-p|\le C_d H_V\,\rho^{K+1},\qquad \rho=2R_Dr/\eta<1/2.
\]
This follows by summing all \(|\alpha|=k>K\) and using \(\binom{k+d-1}{d-1}\le2^{k+d-1}\). If the true terminal/row supplier allows only a smaller \(\eta_V\), use a genuine inf over bases or keep the bound restricted to verified same-history cells; a donor spectral gap alone does not certify a terminal contact estimate. Analyticity is needed only of n, not the actual smooth collar.

For a real polynomial of degree ≤K on a cube (use real Taylor coefficients because n is real on the real section), \(\|p\|_\infty\le C_d(K+1)^{2d}|Q_V|^{-1}\int_{Q_V}|p|\). Proof: Markov's inequality in each coordinate bounds each derivative by \(K^2\|p\|_\infty/(R_Dr)\), so from any maximum of |p| an inward box of side \(R_Dr/[4d(K+1)^2]\) has magnitude ≥3/4 of the maximum. Its volume proves the inequality even if the maximum is at a corner. Combining with the exact weighted Haar equivalence and bounded W ratios, for each V,
\[
 \int_{A_D\cap B_a}W|n|
 \le C_D\,g_\beta(a)(K+1)^{2d}
 \bigg[\int_{A_{D_2}}W|n|+\rho^{K+1} r^d W(V) q_\sigma(V) B_{\rm src}(V)\bigg].
\]
Average over V with normalized conditional Haar restricted to \(A_{D_1}\); its volume lower absorbs \(r^d\). Integrate the unchanged exteriors. Thus for the very literal full mark under consideration, assuming the tube geometry selected from its rows,
\[
 \mu_{\rm abs}(B_a)
 \le \mu_{\rm abs}(A_D^c)
 +C_D g_\beta(a)(K+1)^{2d}
 \left[1+\rho^{K+1}\,
 \frac{\int_{A_{D_1}}W q_\sigma B_{\rm src}}{Z_{\rm abs}}\right].
\]
No leading diagnostic-Pf moment comparison remains. The true smooth collar stays inside every integral; only adjacent weights were compared on a controlled neighborhood. If the mark is a sum with moving endpoints, select a legitimate common frame and prove its geometry, or retain the explicit distinct pair-specific budgets against the original full-sum denominator. Reweighting by sum of absolute terms is not allowed.

## Choosing degree and size dependence
For fixed \(\rho<1/2\) choose \(K\) as the smallest nonnegative integer with \(\rho^{K+1}\mathcal M\le1\), where \(\mathcal M=\int_{A_{D_1}}W q_\sigma B_{\rm src}/Z_{\rm abs}\) or any verified upper. The geometrical factor loses only \(O([1+\log_+\mathcal M/|\log\rho|]^{2d})\); this is useful at thresholds below that polynomial loss and canonical beta. For exponential local attachments \(E_0^2\) on a fixed number of stars and a fixed-rank projection onto the literal rows, the added Pf weight itself satisfies the pointwise estimate
\[
 1\le q_\sigma/q\le
 \exp\!\left[\tfrac12\sum_j\log\bigl(1+(\sigma/m)s_j(E^2)\bigr)\right]
 \le \exp\!\big(C[1+\log_+(\sigma/m)]^5\big)
\]
for fixed attachment strengths. Proof: \(\|A^{-1}\|\le1/m\) for actual positive massive donor and accretive terminal; singular-value min-max for \(I+\sigma A^{-1}E^2\) gives the upper, and charge-compatible positivity gives the lower by accretive determinant continuation. By counting sites inside distance \(R\asymp1+\log_+(\sigma/m)\) of the stars, there are \(O(R^4)\) eigenvalues at most a constant, each logarithm \(O(R)\); the exponentially localized tail contributes O(1) with a sufficiently large proportionality in R. A fixed-rank row projection shifts the tail counting by a bounded rank via min-max, and its top terms cost O(R). This does not prove \(Z_{\rm top}/Z_{\rm abs}\) nor a uniform \(B_{\rm src}\); it makes all of them only logarithmic costs in K. A score-grade application still needs a target rate, the actual hot-mark probability and a comparison to \(|I|\) if making a signed-relative statement.

## Checks
Exact Taylor replay with \(n(z)=(1-z)^{-1}\) for \(z=1/16,K=3\): \(n-\sum_{j=0}^3 z^j=1/61440\), exactly \(z^4/(1-z)\). Markov/corner check \(p(x)=x^K\) on [0,1] has sup-to-mean \(K+1\), below the proved (K+1)^2 scale. Both refer to the coefficient and inequality arguments; the physics geometry, raw continuation and weights above are those of the actual overlap, not these fixtures.