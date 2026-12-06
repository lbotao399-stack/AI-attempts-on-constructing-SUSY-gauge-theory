# C15: exponential spatial decay with the full thermal gain on sparse native charts

Use exactly the 22:42 genuine positive native terminal Pfaffian/Wilson–Haar law on separated regular product link-log charts, with identity AP exterior, fixed finite patch shapes and fixed terminal width. Chart radius is sufficiently small and fixed; each relative linear plaquette curl is injective (or work in the previously justified exact gauge-saturated chart). All active patches are at a sufficiently large fixed minimal separation. Let \(m_x\) be the actual full terminal mixed gauge expectation, with its literal local transported projector. Then for all sites/blocks \(x,y\),
\[
 \big|\operatorname{Cov}_\mu(m_x,m_y)\big|
 \le \frac{C}{(1+\beta)^2}\exp[-c\,d(x,y)] .
\]
The constants are independent of \(N\), patch count up to packing, and \(\beta\ge0\). This concerns the separate gauge term in C15, not the intrinsic particle–hole covariance or the unrestricted physical gauge measure.

**True conditional Gaussian tails.** Write \(\theta_i\) for the finitely many real link-log coordinates at patch i. Condition on the actual other patch values. The Wilson plaquette action splits exactly across patches. On the regular symmetric box the relative action lies between \(c|\theta_i|^2\) and \(C|\theta_i|^2\), with uniform upper and lower bounds on the Haar and original smooth local collar factors. The actual terminal Pfaffian factor relative to its value with patch i reset to identity is bounded above and below by fixed constants uniformly in the other patch values by the native one-patch log trace estimate. Terminal accretivity throughout the admitted chart fixes positivity and makes this ratio actual, not a surrogate. The conditional denominator has the lower bound obtained on a radius \(c/\sqrt{1+\beta}\) identity sub-box. It follows by Gaussian scaling that for every fixed \(q\ge1\), \(s\ge1\),
\[
 \mathbb E_\mu\!\left[(1+\beta)^q|\theta_i|^{2q}
 {\bf1}_{(1+\beta)|\theta_i|^2>s}\mid\theta_{-i}\right]\le C_q e^{-c_q s},
 \qquad \|\theta_i\|_{L^{2q}(\mu)}\le C_q(1+\beta)^{-1/2}.
\]
At small \(\beta\) the same bounds follow by compact support and adjusting the constants. No independence between patch variables is required.

**Anchored derivative.** The prior native terminal calculation has zero first derivative at the full identity by global color conjugation, and \(|\partial_i\partial_j m_x|\le C e^{-a[d(x,i)+d(x,j)]}\), uniformly throughout the product chart. For fixed bounded width it includes all derivatives of the original transported projectors. Integrating along the radial line from identity gives
\[
 |\partial_i m_x(\theta)|\le C w_{xi}\sum_j w_{xj}|\theta_j|,
 \qquad w_{xi}=e^{-a d(x,i)}.
\]
The weights sum uniformly by packing. In particular \(\|m_x-m_x(0)\|_2\le C/(1+\beta)\) by two factors of the fourth moment.

**Deterministic clipping, not a new measure.** For \(s\ge1\), define \(\widehat\theta_i\) by radial clipping at \(\sqrt{s/(1+\beta)}\); it remains in the same box. Set \(\widehat m_x(\theta)=m_x(\widehat\theta)\) and still evaluate it in the *original* law \(\mu\). Each coordinate-replacement oscillation obeys \(\delta_i\widehat m_x\le Cs\,w_{xi}/(1+\beta)\) by the anchored derivative estimate and uniform packing. On the segment from \(\theta\) to \(\widehat\theta\), every coordinate magnitude is bounded by its original \(|\theta_j|\). Hence
\[
 |m_x(\theta)-\widehat m_x(\theta)|
 \le C\Big[\sum_i w_{xi}|\theta_i-\widehat\theta_i|\Big]
         \Big[\sum_j w_{xj}|\theta_j|\Big].
\]
Hölder in \(L^4\), the true conditional tail, and packing imply an \(L^2\) error \(C(1+\beta)^{-1}e^{-cs}\) with no global union bound or independence assumption. The clipped and unclipped centered \(L^2\) norms are both \(O((1+\beta)^{-1})\).

**Covariance comparison in the true law.** The previous pairwise native endpoint identity supplies Dobrushin influences \(C_{ij}\le C_0e^{-c_0d(i,j)}\). With sufficiently separated patches one can fix \(b>0\) so that both row and column sums of \(C_{ij}e^{b d(i,j)}\) are less than 1, by packing. Therefore the nonnegative resolvent \(R=(I-C)^{-1}\) has weighted entries \(R_{ij}\le C e^{-b d(i,j)}\). For clarity, the standard covariance bound can be obtained directly from the rate-one reversible patch heat-bath \(P_t\): its single-discrepancy coupling gives \(\delta_i P_tG\le\sum_j[e^{t(C-I)}]_{ji}\delta_jG\), with convention that \(C_{ji}\) bounds the effect of altering patch i on update j. Integrate
\[
 \operatorname{Cov}(F,G)
 =\int_0^\infty \sum_i \mathbb E\!\left[\operatorname{Cov}_i(F,P_tG)\right]dt ,
\]
using exponential mixing for every finite chart and \(|\operatorname{Cov}_i(F,H)|\le\delta_iF\,\delta_iH\). Thus the clipped covariance is bounded by
\[
 C s^2(1+\beta)^{-2}\sum_{i,j} w_{xi} e^{-b d(i,j)} w_{yj}
 \le C s^2(1+\beta)^{-2}e^{-c d(x,y)}.
\]
The final convolution follows by the triangle inequality after weakening all exponential rates and summing residual exponents by packing. The two clipping errors each contribute \(C(1+\beta)^{-2}e^{-cs}\) by centered Cauchy–Schwarz. Set \(s=1+d(x,y)\) and absorb the polynomial into a weaker spatial rate. This keeps the full thermal power while obtaining spatial decay. No change to the physical integration, conditions, or scoring gate.

## Separate covariance control for rare index sectors

Now use the genuine admitted sparse product charts of the 22:12 many-patch index bound, possibly with nonregular topological components, not necessarily the preceding small regular chart. Let \(Q_i\) be the bounded isolated half-index of patch i and \(p_\beta=C(1+\beta)^{3M/2}e^{-a\beta}\) be the established uniform conditional probability that \(Q_i\ne0\), for at most M variable links per patch. Integer index additivity and the pairwise exponentially localized Dobrushin influence remain valid on these original domains. Then
\[
 |\operatorname{Cov}(Q_i,Q_j)|\le C p_\beta e^{-c d(i,j)},\qquad
 |\operatorname{Cov}(Q_i,m_x)|\le C p_\beta e^{-c d(i,x)}.
\]
To see this, condition on patch i. For two allowed values a,b of that complete patch, couple the true conditional Gibbs states on all remaining patches using rate-one heat baths with i frozen to a or b, respectively. If \(p_j\) is maximal disagreement in the coupled stationary limit, the influence inequality gives \(p_j\le \sum_{k\ne i} C_{jk}p_k+C_{ji}\), so \(p_j\le C e^{-c d(j,i)}\) by weighted resolvent. This can equivalently be justified using finite-time coupling and passing to a limsup, since each conditional heat bath is contracting. For \(F=Q_j\) this gives an \(O(e^{-c d(i,j)})\) bound for \(\operatorname{osc}_{a}\mathbb E[F\mid\theta_i=a]\); for \(F=m_x\) use its true deterministic pointwise one-patch oscillations \(Ce^{-a_0 d(x,j)}\) and include the direct change of patch i, giving \(O(e^{-c d(i,x)})\). Finally subtract \(\mathbb EF\) and use \(\mathbb E|Q_i|\le Cp_\beta\):
\[
 |\operatorname{Cov}(Q_i,F)|
 \le \mathbb E|Q_i|\,
 \operatorname{osc}_{a}\mathbb E[F\mid\theta_i=a].
\]
At \(i=j\), bounded \(Q_i\) times the rare-event probability suffices. The fixed single-patch index bound comes, for instance, from \(|\operatorname{ind}D|\le C S_W\) and bounded local Wilson action. This is topology covariance in true sparse support, not a claim of dilute topology on the ambient unconditioned law.
