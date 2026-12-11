# B08.5 research: a spectral-tail criterion for adaptive physical edits

2026-12-11 04:12 UTC. Exact reduction of endpoint mark correlation, followed by a sufficient averaged condition for the protected-subtracted physical mass contrast. No alteration of the original coupling, positive source law, or cutoff; no proof of the required tail and no score claim.

Use the actual chord mark \(\Xi(x)=\sum_\ell d_\ell e^{-2\kappa\operatorname{dist}(x,\partial\ell)}\) from 03:42. For endpoint \(i\) let \(P_i(t)=\mathbf1_{0<|A_i|\le t}\), with its *actual* kernel excluded only in this spectral statistic, and \(H_{i,\ell}(t)=\operatorname{Tr}(S_\ell^2 P_i(t))\). Then
\[
 \mu_i((0,t])=\operatorname{Tr}(\Xi P_i(t))=\sum_\ell d_\ell H_{i,\ell}(t).
\]
No product of separate expectations is valid for adaptive edits. Instead for any history with \(\sum d_\ell\le D\) and \(d_\ell\le d_*\),
\[
 \mu_i((0,t])\le \inf_{u\ge0}
 \{D u+d_* \sum_\ell(H_{i,\ell}(t)-u)_+\}.
\]
This is the exact optimal envelope given just the two chord budgets and the observed nonnegative \(H_{i,\ell}\)'s: sort the \(H\)'s, fill the largest first at \(d_*\), and use the last threshold in the displayed dual expression. That optimum need not be attained by any physical edit; it is an upper bound for each actual edit. In addition \(\|\Xi\|\le C d_*\) because the sum over *all* lattice links of the exponential envelopes is uniformly bounded per site.

A usable participation version for \(r>1\) is
\[
 \mu_i((0,t])\le C D^{1-1/r}d_*^{1/r}
 \left[\sum_x \big(\operatorname{tr}_{\mathrm{spin,color}}P_i(t)(x,x)\big)^r\right]^{1/r}.
\]
Apply Hölder to the exact chord sum, and Jensen with the normalized exponential kernels, summing over links. The normalized global count alone omits the moment inside the bracket. If soft states concentrate, sorted adaptive chords can preferentially sample that concentration; diffuse control or an actual bound on the joint tail can remove that problem. This statement does not assert either property under the native law.

**Sufficient pressure criterion on the original histories.** Let \(\mathbb E\) denote the actual positive normalized joint history law in the pressure application (not a frozen exterior or an independent mark). Suppose for both endpoints
\[
 \mathbb E\mu_i((0,t])\le C_N t^p,\qquad 0<t\le1,\quad 2<p<4,
\]
with a fixed \(d_*\). Exclude only the explicit rank term of the physical contrast, as in 03:12. Writing \(G_i(s)=Q_i(A_i^2+s^2)^{-1}Q_i\) there, spectral layer-cake or dyadic sums from \(s\) give
\[
 \mathbb E\operatorname{Tr}(\Xi G_i^2)\le C_p C_Ns^{p-4},\qquad
 \mathbb E\operatorname{Tr}(\Xi A_i^2G_i^2)\le C_p C_N,\qquad
 \mathbb E\operatorname{Tr}(\Xi G_i(A_i^+)^2)\le C_p C_Ns^{p-4}
\]
for \(0<s\le1\). On \(0<\lambda<s\) the last integrand is bounded by \(s^{-2}\lambda^{-2}\), requiring \(p>2\), and on \(\lambda>s\) it is bounded by \(\lambda^{-4}\), requiring \(p<4\) for the stated power. This is why the protected leakage is not covered by a bound only on the usual massive propagator. If no zero mode moves, the leakage terms vanish and a different weaker tail criterion can apply.

For \(\gamma=b/\sqrt{1-b^2}\le1\) and \(\alpha=a/\sqrt{1-a^2}>0\), combine Cauchy–Schwarz in the *actual joint law* with the endpoint factorization to get
\[
 \mathbb E\big|\Delta F-\tfrac12(q_1-q_0)\log(\alpha/\gamma)\big|
 \le C_{p,\delta,d_*}C_N\big(\gamma^{p/2}+\gamma^{p-2}\big).
\]
Indeed the bulk integrates \(s\cdot s^{(p-4)/2}\), and the two leakage squares integrate \(s\cdot s^{p-4}\). The bound is uniform in \(\alpha\downarrow0\) after the explicit rank term is removed. It applies to the log contrast, not automatically to a Pfaffian ratio or differentiated Ward insertion. Neither normalization nor rare sign changes are dismissed. If available the exact signed leakage difference is preferable to this absolute envelope.

Diagnostic: 6,250 integer admissible chord-budget arrays, with an exact check of the sorted primal and threshold dual envelope. The analytic proof above is independent of this scalar diagnostic. Remaining native problem: prove a sufficiently small actual \(C_N\) at the physical scale, or obtain signed cancellation in the near-zero regime when this sufficient absolute-moment condition fails.
