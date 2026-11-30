# A weighted angular forest for the original Ward running masses

Issue 149, Wilson–Majorana B08. Li Botao, human operator. Calculation by OpenAI Codex at `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. On every cubic period $3\mid N$ with $\beta=4\log N/K$, $K>0$ fixed, the [all-period Ward bounds](all_period_angular_ward.md) hold with
$$
 u=\frac{4867}{10000}.
$$
At $t=N/3$ on the negative and positive running masses $m=\mp12/(25\beta)$, respectively, the upper rates for $(\beta/N)\log\|\mathcal W(t)\|$ become $-67/15000$ and $-9667/15000$. The same respective upper rates hold for the sum of the absolute original numerator and fitting determinant in squared signed-vacuum units. The four-direction estimate integrates all original fine links. If instead the *same spatial event* is required to enforce the mass floor at every possible temporal assignment, the spatial angular proof below gives $u=2603/10000$ in the [conditional forest and restoration estimate (2)](../reviews/conditional_angular_forest.md).

## Selecting a forest after the angular energy comparison

In the [forced auxiliary box calculation](../reviews/conditional_angular_forest.md) give the open rectangle volume $v$ and sides in $[L,2L]$ with $L$ a fixed small multiple of $\sqrt\beta$, rounded as there. Take $p=4$ integrated angular directions, or $p=3$ for the spatial flag with arbitrary temporal links. A low Neumann mode at threshold $u/\beta$ supplies a set $S$ with $s=|S|\ge(1-\alpha)v$ and unit color directions $n_x$ such that the sum over its internal angular bonds of the squared mismatch $|n_x-R_{xy}n_y|^2$ is at most $2u v/[\beta(1-2\delta)^2]$. The coarea choice also bounds the number of edges between $S$ and its complement by $C_{\delta} v/\sqrt\beta$. The profile deficits $\delta,\alpha>0$ can be fixed arbitrarily small before the cutoff limit. For the spatial flag, minimization over all temporal links in the Neumann form leaves the temporal scalar amplitude gradient as in the cited calculation.

For this witness choose an angular coordinate axis on which the total mismatch is least. Its share is at most $1/p$. Attach weight $r>1$ to every internal edge in that axis, and weight one to every other angular edge. The weighted mismatch sum is at most
$$
 \frac{2u v}{\beta(1-2\delta)^2}\frac{r+p-1}{p}.                     \tag{1}
$$
There are just $p$ choices for the selected axis. The upper expectation bound below is established separately at each fixed choice, then combined by a union bound over the witness and its set $S$; there is no field-dependent choice of the test inside an unconditioned expectation.

The edges of weight $r$ form disjoint open lines. The number of their nonempty runs, including isolated sites of $S$, is at most $C(v/L+v/\sqrt\beta)$ at fixed $\delta$. Each start is a lower-face site of the open rectangle or follows a cut edge in the chosen axis. This count times $\log\beta$ is $o(v)$. The number of internal light edges is at least $(p-1)v-C_p(\alpha v+v/L)$. At fixed independent sphere directions in the angular integral, integrate all light edge factors by conditional expectation, one at a time under the same forced law. The [original one-link Wilson Laplace bound][aux] costs at most $3/(3+4\lambda)+o(1)$ for each, at fixed tilt $\lambda>0$. The remaining heavy lines have no cycles. Integrating successive leaf directions with the uniform sphere law gives the exact factor $(1-e^{-4r\lambda\beta})/(4r\lambda\beta)$ for each of their $s$ minus number-of-runs edges. This step requires every light angular edge to be mutable. In the spatial version only the three spatial axes enter this argument.

## The anisotropic tangent determinant

In the [tangent Gaussian trial][tangent], multiply each tangent adjacency block by its edge weight. With $A$ this weighted symmetric adjacency, $a=2(r+p-1)$ bounds its operator norm by the row and column sums. Take Gaussian precision $2\lambda\beta[(a+\tau)I-A]$ at fixed $\tau>0$. Stereographic projection and the marginal fourth-moment bound of the trial proof give an entropy term
$$
 s[\log(4\lambda\beta)-1]+\tfrac12\log\det[(a+\tau)I-A]+O_{r,\lambda,\tau}(v/\beta).
$$
The expected weighted mismatch excess times $\lambda\beta$ is at most $\tfrac12\operatorname{tr}[(aI-A)((a+\tau)I-A)^{-1}]+O_{r,\lambda,\tau}(v/\beta)\le s+O_{r,\lambda,\tau}(v/\beta)$, by the weighted degree bound. In the comparison with the heavy-line integral the scale $\log(4\lambda\beta)$ cancels, leaving $-\log r$ per occupied site, up to the $o(v)$ run-count loss.

For positive integer weights $w_1,w_2,\ldots,w_p$ with $w_1/w_2=r$ and $w_j=w_2$ for $j>1$, let $R_{2j}$ be the sum of the products of these weights on all returning unrestricted walks of length $2j$ in the $p$ axes, and put $D=2\sum_{i\;\mathrm{axes}} w_i$. Then an upper bound on the tangent log determinant per tangent coordinate, after the heavy-line cancellation, is arbitrarily close from above to
$$
 \log(D/w_1)-\sum_{\substack{1\le j\le16\\\mathrm{walk\ orders}}}
                \frac{R_{2j}}{2jD^{2j}}.                            \tag{2}
$$
Indeed the open graph is bipartite, so the odd traces vanish and each even trace of its real symmetric $A$ is nonnegative. At $\tau>0$, expand the convergent log determinant and truncate after order 32 to bound it above. On a box of internal fundamental plaquette price at most $\eta v$, the [fixed finite-walk comparison][flat] applies to each walk with the same scalar product of its positive edge weights. Its proof telescopes tangent-to-transport differences controlled by the unweighted mismatch, then fills the closed word with a fixed number of plaquettes to compare its holonomy with identity. The translated trace deficit per site is $O_j(\alpha+L^{-1}+\beta^{-1/2}+\sqrt\eta)$ before multiplication by that fixed word weight. For $p=3$ these walks stay inside one spatial slice. Thus each of the finitely many even traces divided by $2s$ approaches its flat return sum to arbitrarily small prescribed tolerance. Send $\tau$ and the profile and price tolerances small. The rectangle with larger price has conditional probability $e^{-c_\eta\beta v}$ by the same cap comparison. In the spatial flag version its pure-gauge reference may match all prescribed temporal links along the open time lines.

Combining (1), (2), the light-link factors and the entropy of choosing $S$ gives an $e^{-c v}$ forced bad-box probability whenever
$$
 2\lambda u\frac{r+p-1}{p}
 +\log(D/w_1)
 -\sum_{\substack{1\le j\le16\\\mathrm{walk\ orders}}}\frac{R_{2j}}{2jD^{2j}}
 -(p-1)\log(1+4\lambda/3)<0.                                       \tag{3}
$$
For each strict choice take all tolerances small enough to preserve its sign. The number of high-site sets has entropy per site tending to zero with $\alpha$; the finite choice of axis costs $\log p/v$. Conditional comparison of the forced mass addition to the adaptive one costs at most $e^{C u v/\beta}$ on good rectangles by the local heat bound. This gives the joint bound for prescribed bad rectangles and the [signed removal of all bonuses](signed_temporal_decay.md#removing-the-mass-corrections-in-a-bordered-determinant) for every fixed $b<u$. The all-period Gram and screened Ward products stated above follow by the same three separated cuts, with the new angular coefficient throughout.

For $p=4$ take weights $(7,5,5,5)$ and $\lambda=41/20$; for $p=3$ take weights $(13,10,10)$ and $\lambda=27/10$. In both cases the exact rate (3) is less than $-1/5000$ at the displayed $u$. To verify, $R_{2j}$ is $(2j)!$ times the coefficient of $z^j$ in
$$
 \prod_{i\;\mathrm{axes}}\left[
   \sum_{\substack{0\le k\le16\\\mathrm{return\ pairs}}}
                   \frac{w_i^{2k}z^k}{(k!)^2}\right].
$$
The two directions of each coordinate must each have exactly $k$ steps. For $X=(1+4\lambda/3)^{p-1}w_1/D>1$, the first 36 positive terms of the odd-power logarithm at $(X-1)/(X+1)$ give a rational lower bound for $\log X$. The [integer and rational check](check_angular_axis.py) verifies both margins and the endpoint rates.

[aux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md
[tangent]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/correlated_forest_mass.md
[flat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md
