# Independent AI review of the correlated direction trial

OpenAI Codex for Li Botao, 26 November 2026. I checked the proposed modification of the [original forced-box forest proof](spacetime_forest_orientation_gap.md), its [one-link staple estimate](forced_link_staple_gap_review.md), and the [physical odd-sector argument](necessary_mass_for_supercharges.md). The gain $1/24$ in the probability exponent per site is valid. It applies on the strict mass intervals identified below.

**Trial law and its entropy.** Let $S$ be any of the induced strict-interior vertex sets used in the original proof, $v$ the size of its ambient rectangle, and $n_x$ a witness unit direction at each of its sites. Choose an orthonormal tangent frame $P_x$ at $n_x$, with two columns in real color space. The off-diagonal adjacency blocks for neighboring sites are $A_{xy}=P_x^T R_{xy}P_y$, with $A_{yx}=A_{xy}^T$. Because $S$ lies in an open rectangular lift, it is bipartite even when the original periodic cube has odd side. Any seam sign has already been removed on the rectangle. Each block is a contraction, $\|A\|\le8$ by its row and column block sums, and $\operatorname{tr} A^2\le16v$ by counting each unoriented edge twice and bounding the squared Frobenius norm of its frame block by two.

For $\rho=1/16$, let $z$ be the centered joint real Gaussian with covariance $(I+\rho A)/(2\mu\beta)$. The matrix $I+\rho A$ is positive with eigenvalues in $[1/2,3/2]$. Use the unit-derivative stereographic chart
$$
n'_x=\frac{(1-|z_x|^2/4)n_x+P_x z_x}{1+|z_x|^2/4}.
$$
In these coordinates sphere probability is $(4\pi)^{-1}(1+|z_x|^2/4)^{-2}\,d^2z_x$. Each Gaussian marginal has covariance $I/(2\mu\beta)$. Its image's relative entropy to sphere probability is exactly $\log(4\mu\beta)-1+2\mathbb E\log(1+|z_x|^2/4)$, with correction bounded by $1/(2\mu\beta)$. Product changes of variables preserve the mutual information. The joint correlation cost is $-\tfrac12\log\det(I+\rho A)$. Bipartite symmetry under vertex parity pairs eigenvalues $a_i$ with $-a_i$, so this cost is bounded by
$$
-\tfrac14\sum_i\log(1-\rho^2a_i^2)
\le\frac{\rho^2}{4(1-1/4)}\operatorname{tr} A^2
\le v/48 .
$$
No global smooth choice of the tangent frames is needed. The bound on the direction integral holds for every witness separately before Markov's inequality; measurable frames can also be selected on finitely many Borel charts.

**Edge energy.** With $c_{xy}=n_x^TR_{xy}n_y$, the mean squared chord is $2-2\mathbb E[(n'_x)^TR_{xy}n'_y]$. Terms pairing a tangent numerator with a normal numerator vanish by the joint inversion $z\mapsto-z$. The product of the two normal multipliers has expectation $1-1/(\mu\beta)+O(\beta^{-2})$, using the fixed marginal second moments. The tangent–tangent term is $\rho\|A_{xy}\|_F^2/(2\mu\beta)+O(\beta^{-2})$. These remainders are uniform in the box, bases, transport and centers: the error of the radial quadratic expansion and the denominator errors in the tangent term use fourth Gaussian moments, with all marginal covariance norms fixed. Consequently the edge cost is at most
$$
|n_x-R_{xy}n_y|^2+\frac{2-\rho\|A_{xy}\|_F^2}{\mu\beta}
+O(\beta^{-2}).
$$
The frame-block identity $\|A_{xy}\|_F^2=1+c_{xy}^2$ follows by expanding the traces of the two tangent projections. Thus $\|A_{xy}\|_F^2\ge2-|n_x-R_{xy}n_y|^2$, including antiparallel directions. The original low-mode witness bounds the sum of squared chords by $2uv/[\beta(1-2\epsilon)^2]$, and the number of edges is at least $(4-8\alpha)v-O(v/B)$ with $B$ the short box length. The favorable term from the tangent correlations approaches $8\rho\lambda v/\mu$ after sending the shape losses to zero. The $O(\beta^{-2})$ per-edge remainder gives $o(v)$ after multiplication by $\lambda\beta$.

**Rate and scope.** Use this trial in the entropy lower bound on the same positive $J_S$ of the original proof. Its upper expectation still integrates the original independent sphere measure in the definition of $J_S$ and uses exactly the conditional nonforest staple and raw Haar forest estimates. In particular the original measure on gauge links has not been tilted by the choice of correlated witness directions. Taking $\mu=8\lambda$ improves the limiting upper log-rate by $\rho-1/48=1/24$. At a fixed strict margin, choose the witness thresholds, rectangle coefficient, and then the lattice cutoff so all finite tolerances and $o(v)$ terms fit inside the margin. Putting $x=1+4\lambda/3$, the rate is strictly negative when
$$
u<\frac{2[\log(x/2)+1/72]}{x-1}.
$$
The derivative has the sign of $1-1/x-\log(x/2)-1/72$, strictly decreasing for $x>2$, with opposite endpoint signs. At its unique root $x_{\rm new}$ the displayed expression is $2/x_{\rm new}$. This root lies strictly between 2 and the preceding root $x_*$ without the shift.

For the original thermal Wilson problem with $\beta=4/g_N^2$, $g_N^2=K/\log N$, every fixed $b_0<2/x_{\rm new}$ admits $b_0<u<2/x_{\rm new}$ and the source's positive margin $m+u/\beta\ge(u-b_0)/\beta$. The conditional bad-box probability still decays as $e^{-c v}$, with side of order $\sqrt\beta$, uniformly in the original forced exterior. These are exactly the quantitative inputs used in the [finite-time two-arc estimate (6)](multiseam_spacetime_thermal_parity.md), with its own signed unpinned normalization. A reflected odd word supported compactly in the open positive-time half leaves two arcs of length at least a fixed multiple of $N$. Its reflected norm in the physical positive transfer representation is bounded by a fixed polynomial times $\exp[-cN/\log N]$. Under the original hypotheses of convergence, parity, a dense vacuum word domain, polynomial bounds on the fixed-degree renormalizations, and nonzero translations, an odd charge cannot act nontrivially if every such odd vector vanishes. Thus every mass sequence admitting the stated four-charge algebra must satisfy $\liminf(-m_N/g_N^2)\ge1/(2x_{\rm new})$. The endpoint is a necessary restriction. The calculation does not identify a Ward mass or supply a sufficient mass condition.

**Precision trial and the stronger constant.** On the same witness graph, fix $\tau>0$ and use $H=(8+\tau)I-A$ with covariance $(2\lambda\beta H)^{-1}$. Its positive lower eigenvalue is at least $\tau$. Every local Gaussian second and fourth moment needed in the stereographic expansion is bounded by $C_{\lambda,\tau}/\beta$ and $C_{\lambda,\tau}/\beta^2$, respectively, uniformly in the number of vertices. The Gaussian entropy formula in dimension $2|S|$ gives relative entropy to product sphere probability
$$
|S|[\log(4\lambda\beta)-1]+\tfrac12\log\det H+O_{\lambda,\tau}(|S|/\beta).
$$
Here the chart correction is the sum of the single-coordinate expectations $2\mathbb E\log(1+|z_x|^2/4)$; marginal covariances need not be scalar. Both mixed normal–tangent terms still vanish by joint Gaussian inversion. The normal curvature expense for an edge further contains $n_x^T R_{xy}n_y\le1$, so bounding it by one times the two marginal traces is valid. Summed over edges, the quadratic fluctuation contribution to the energy after multiplying by $\lambda\beta$ is at most
$$
\tfrac12\operatorname{tr}[(8I-A)H^{-1}]
=|S|-\tfrac\tau2\operatorname{tr}H^{-1}\le|S| .
$$
Indeed the degree diagonal is at most $8I$ and the cross-covariance term contracts with $A$ in both edge orientations. The quartic remainders contribute $O_{\lambda,\tau}(v/\beta)$. This cancels the $-|S|$ term in the entropy upper bound.

By bipartite symmetry and concavity of the logarithm,
$$
\tfrac12\log\det H
=\tfrac14\sum_i\log[(8+\tau)^2-a_i^2]
\le\frac{|S|}{2}\log\left[(8+\tau)^2-\frac{\operatorname{tr}A^2}{2|S|}\right].
$$
The exact frame identity gives $\operatorname{tr}A^2=2\sum_{xy}\|A_{xy}\|_F^2\ge4E(S)-2\sum_{xy}|n_x-R_{xy}n_y|^2$. Hence $\operatorname{tr}A^2/(2|S|)\ge8-O(\alpha)-O(1/B)-O(1/\beta)$, using $|S|\le v$ and the low-mode energy bound. The factor $|S|\log(4\lambda\beta)$ cancels the original forest Haar price up to $c(S)\log(4\lambda\beta)=o(v)$. For fixed $\tau$ the remaining determinant cost per ambient site is bounded, after arbitrarily small shape losses, by $\tfrac12\log[(8+\tau)^2-8]$. Its limit as $\tau\downarrow0$ is exactly $\tfrac12\log56$.

The resulting strict rate condition is
$$
2\lambda u+\tfrac12\log56-3\log(1+4\lambda/3)<0.
$$
Equivalently the optimized endpoint is $2/x_{56}$ where $x_{56}>2$ uniquely solves
$$
\log(x_{56}/2)+\tfrac16\log(8/7)=1-1/x_{56}.
$$
At any strict $b_0<2/x_{56}$, choose $u>b_0$ and $\lambda>0$ leaving a strict negative margin. Then choose $\tau>0$ small enough, fix the directional tolerances and box coefficient, and only then take the cutoff large. The proof never uses a Gaussian with $\tau=0$ or a joint large-volume estimate uniform down to $\tau=0$. The two-arc argument first holds on each finite temporal period equal to the spatial side in lattice units. At fixed physical period its two positive-width gaps give $N/\log N$ in the exponential as the lattice is refined. A subsequent physical infinite-volume limit, if taken, uses those continuum compact-word correlations. No infinite-time ground-state limit is used to identify a finite-time norm. The necessary mass ratio under the same physical hypotheses is consequently $\liminf(-m_N/g_N^2)\ge1/(2x_{56})$.
