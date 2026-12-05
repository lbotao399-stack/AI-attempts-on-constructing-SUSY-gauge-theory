# Literal nodal Hellinger budget for actual common-start absolute-source paths

Use the same original \(\nu_a\), literal \(J_a,J_b\), actual absolute \(\mu_a=|J_a|\nu_a/H_a\), source-only comparison \(\widetilde\mu=|J_b|\nu_a/\nu_a|J_b|\), and final actual \(b\) absolute law as in [the fixed-block trajectory analysis](OVERLAP_ABSOLUTE_MARK_GIBBS_PATH_AND_NODAL_BUDGET.md). This is useful when \(D_{\rm KL}(\mu_a\|\widetilde\mu)\) is unavailable because the literal new mark has zeros. No new action, source, or assumption of mass-stationary mixing is introduced.

Use the unhalved squared Hellinger convention \(h^2(P,Q)=\int(\sqrt{dP}-\sqrt{dQ})^2\) against a common dominating measure. Let \(h_*^2=h^2(\mu_a,\widetilde\mu)\) (requiring both global source normalizations positive). For any exterior, write \(p(e),q(e)\) for the two exterior marginal densities and \(h_e^2\) for the conditional squared Hellinger distance when both are supported. If \(p(e)>0,q(e)=0\), take any completion for the intermediate; \(h_e^2\le2\) still holds. The exact square-root identity gives
\[
 h_*^2 = \int (\sqrt p-\sqrt q)^2+\int\sqrt{p q}\,h_e^2 .
\]
On \(p\le4q\), one has \(p h_e^2\le2\sqrt{pq}\,h_e^2\). On \(p>4q\), use \(p\le4(\sqrt p-\sqrt q)^2\) and \(h_e^2\le2\). As a result,
\[
 \mathbb E_{\mu_a^\mathrm{ext}} h_e^2 \le 8 h_*^2
\]
uniformly for each actual block. No uniform conditional absolute normalization, sign partition or RN upper is required.

## A stopped-likelihood path bound without entropy smoothing

For arbitrary finite sequential laws \(\mathbb P,\mathbb Q\) from the same starting law, let \(h_i^2\) be the conditional transition Hellinger cost evaluated at the \(\mathbb P\) prefix (use chosen regular conditional kernels). Set \(S=\sum_i\mathbb E_\mathbb P h_i^2\). Define a comparison path \(\mathbb Q'\) using \(\mathbb Q\) transitions until its prefix likelihood relative to \(\mathbb P\) first exceeds 4, or a transition reaches a prefix singular relative to \(\mathbb P\); after that stop it uses the \(\mathbb P\) transition kernels, with an arbitrary common version off their support. This is a proof device. One can implement the stopping rule with transition densities relative to the sum of the two kernels; a first \(\mathbb Q\)-singular transition is measurable and remains singular in the full prefix.

On \(\mathbb P\) prefixes write \(L_i=d(\mathbb Q'_i)_{\rm ac}/d\mathbb P_i\). Before stopping, \(L_i\) is the usual conditional likelihood product and \(L_i\le4\), and on a nonsingular stop \(L_i>4\) freezes after reverting to the base transitions. After a stop, the conditional Hellinger cost of \(\mathbb Q'\) relative to the base is zero. At an active history the conditional square-root likelihood expectation is the affinity \(1-h_i^2/2\), including the case of a singular part. Consequently the exact affinity recursion gives
\[
 h^2(\mathbb P,\mathbb Q')
 =\sum_i \mathbb E_{\mathbb P}\bigl[
     \mathbf1_{\{\mathrm{active\ before}\ i\}}\sqrt{L_{i-1}}\,h_i^2
   \bigr]\le 2S .
\]
On the stopped nonsingular event, \((\sqrt{L_s}-1)^2\ge L_s/4\); the stopped singular part contributes its entire \(\mathbb Q'\) mass to Hellinger. Thus \(\mathbb Q'(\mathrm{stop})\le4h^2(\mathbb P,\mathbb Q')\). The two comparison laws have identical pre-stop transitions and the same stop probability, so they can disagree with probability at most that stop mass. Combining with \(d_{\rm TV}\le h\),
\[
 d_{\rm TV}(\mathbb P,\mathbb Q)
 \le\min\{1,\sqrt{2S}+8S\}\le C\sqrt S.
\]
This proof explicitly covers failed mutual absolute continuity through singular-prefix stopping; it does not need any log likelihood integrability at literal nodes.

Use \(\mathbb P=\mathbb P_a\) and \(\mathbb Q=\widetilde{\mathbb P}\) for the source-only bridge. The base prefix at each fixed-block update obeys the true \(\mu_a\) domination \(C_0\), so \(S\le8C_0s h_*^2\) by the exact conditional disintegration above. Hence the source contribution to the full actual path distance is at most \(C\sqrt{C_0s h_*^2}\), with no entropy or smoothing logarithm. Take the minimum with the direct relative \(L^1\) path bound, and add the same true top likelihood martingale term between source-only bridge and actual \(b\) paths. This applies to finite common-start actual paths, not to their possibly distinct stationary laws.

## True primitive nodal supplier for the Hellinger budget

Let \(P_a\) be the positive marked right/left cofactor budget and \(c=e^{\log(b/a)}-1\) for \(b\ge a\). Under the prior literal derivative bound, \(\big||J_b|-|J_a|\big|\le cP_a\) on every history. The elementary square-root difference is bounded by \(\min(cP_a,c^2P_a^2/|J_a|)\), interpreted using the first bound at a node. The triangle inequality for normalized amplitude vectors gives
\[
 h_*^2\le\frac4{H_a}\nu_a\left(\sqrt{|J_b|}-\sqrt{|J_a|}\right)^2
 \le 4c\,\frac{\nu_aP_a}{H_a}\ \mathbb E_{\rho_a}\min(1,c/Y),
 \quad
 \rho_a=P_a\nu_a/\nu_aP_a,\quad Y=|J_a|/P_a.
\]
The positive-mark normalized law here is the original one used in the nodal-budget calculation, not a reference ensemble. Make the last factor \(1\) on \(Y=0\), and ignore \(P_a=0\) under \(\rho_a\). If \(\rho_a(0<Y\le t)\le C t^\alpha\) for \(0<t\le1\), its contribution by dyadic integration is \(O(c^\alpha)\) for \(0<\alpha<1\), \(O(c\log(e/c))\) for \(\alpha=1\), and \(O(c)\) for \(\alpha>1\). An atom \(\rho_a(Y=0)\) contributes separately at first order \(O(c\,\nu_aP_a/H_a)\) times its true mass. Therefore the Hellinger estimate yields a quantitatively different (square-root path cost) use of an actual nodal small-ball estimate, including new zero sets of \(J_b\). Neither an ambient bound on that original nodal CDF nor a score gate is claimed.
