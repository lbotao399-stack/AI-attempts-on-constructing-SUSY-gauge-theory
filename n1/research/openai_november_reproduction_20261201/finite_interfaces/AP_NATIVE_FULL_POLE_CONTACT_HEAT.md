# Original signed subpole matching under heat-transported sources

Use the Wilson–Majorana signed vacuum at the original matched sea and valence mass and a real AP seam. The [all-period comparison](../majorana_elimination/all_period_subpole_conditional_boxes.md) at `afe14cfd98714b2128ecf5cff4926120d0a760da` gives, for any fixed \(b<c_*<b_{\rm pole}\) (taking the donor's comparison coefficient strictly above \(c_*\)), on \(-b/\beta\le m\le0\) within its bare cap, the \(C^{K/2}e^{-\alpha L_*}\) absolute bound for a degree-\(K\) coordinate cofactor divided by the original signed \(Z_m\), with \(\alpha\le\log(1+(c_*-b)/\beta)\). Its uniformity in the coordinate list and its use of absolute integrals are needed below. The running law is the donor's \(\beta=4\log N/K_0\) with \(K_0>0\) fixed.

Let \(2r\) designated slabs have odd degrees. The periodic temporal distance of any designated slab to any distinct slab a matching edge may reach is at least \(D\). Additional even marks can be attached to an existing labeled slot without changing its parity or put into distinct separated slabs; overlapping marks should be grouped before checking the hypothesis. Gauge-dependent starting coefficient suprema sum to \(L_K\). Apply the original fine covariant heat walk to each row as in [the first transport estimate](AP_NATIVE_DIFFUSIVE_MATCHING_EXCLUSION.md), with total temporal heat duration at most \(s\) per row; arbitrary spatial heat duration adds no temporal cost. Products along different fine histories can be dominated by scalar convolution, with each original seam and contact retained in the source being integrated.

In any final matching, select \(r\) distinct inter-label edges incident to odd labels. This is possible because all \(2r\) odd labels must exit and each edge serves at most two of them. Only the selected \(2r\) distinct row endpoints are charged. If \(I\) is their endpoint set and \(\delta_i\) the periodic temporal displacement of row \(i\), then
\[
 L_*\ge rD-\sum_{i\in I}\delta_i,\qquad
 e^{-\alpha L_*}\le e^{-\alpha rD}
       \sum_{|J|=2r} e^{\alpha\sum_{j\in J}\delta_j}.
\]
The subset sum removes the dependence of the chosen edges on the final positions, so one may sum the scalar heat majorants independently. Charge the moment \(\mathbf E e^{\alpha|X_s|}\le2e^{2s(\cosh\alpha-1)}\) only on those rows, and ordinary stochastic mass on all others. Writing \(d\) for the onsite internal dimension, this gives
\[
 |Z_m^{-1}\mathcal I(\mathcal S^{\rm heat}_K)|
 \le L_K {K\choose 2r} (d\sqrt C)^K 2^{2r}
           e^{-\alpha rD+4rs(\cosh\alpha-1)} .
\]
For distinct durations one may use the largest sum of \(2r\) durations instead of \(2rs\). For pure spatial transport the factors \(2^{2r}e^{4rs(\cosh\alpha-1)}\) can simply be omitted.

Use \(\alpha=\min(1,\log(1+(c_*-b)/\beta),D/(8s))\), omitting the last term at \(s=0\). Since \(\cosh\alpha-1\le\alpha^2\) on this interval, the exponent is at most \(-\alpha rD/2\). If \(D\ge\rho N-O(1)\) and \(r\ge1\) is fixed, the same bound now applies to **all degrees at once** whenever \(\sum_KL_K{K\choose 2r}(d\sqrt C)^K=O(N^p)\), for example a fixed factorial source majorant. Polynomial rescaling then vanishes for \(s=o(N^2/\log N)\), without the earlier logarithmic loss for entire sources. Along a matched trajectory supporting a nonzero limit under these hypotheses, \(\liminf(-\beta m)\ge b_{\rm pole}\) follows by taking arbitrary strict margins and subsequences. This does not place the system at the pole, prove an interacting mass or sign, or control \(s\) comparable to \(N^2\).

Quadratic contact transport can alternatively use the donor's [pair-path comparison](../majorana_elimination/subpole_quadratic_source_transport.md). For an extra antisymmetric quadratic weight expanded once per unordered pair, its path cost multiplies the preceding majorant by \(e^{C S_\alpha}\), where \(S_\alpha=\sum_{i<j}\|K_{ij}\|_\infty e^{\alpha d(i,j)}\) in donor conventions. At the marked vacuum, applying the degree-zero absolute estimate to the nonconstant terms bounds \(|Z_m(K)/Z_m-1|\le e^{CS_0}-1\). A division by that actual marked vacuum therefore costs at most \((2-e^{CS_0})^{-1}\) when \(CS_0<\log 2\). No denominator is obtained for unrestricted contacts, or for a convention that fuses operators and destroys the assumed odd slots.

[Exact matching replay](check_ap_native_endpoint_matching_heat.mjs) verifies the subset geometry on independent periodic-displacement fixtures.
