# The original magnetic pair from positive source strengths

Fix the side $n$ in [the original magnetic geometry](../../lattice_gap_statement_20261229/LatticeGap/Xi/Ensemble.lean). Set $V=n^4$ and $m=12V+1$. Here $m$ is the number of distinct sampling nodes. The physical mass stays zero.

## Exact cancellation

For $0\le j\le 2m$ with $j\ne m$, [CentralNodes](CentralNodes.lean) uses
$$
z_j=\left(\frac{j-m}{m}\right)^2,\qquad
w_j=-\frac{(-1)^{2m-j}\binom{2m}{j}}{(-1)^m\binom{2m}{m}},\qquad
m^{-2}\le z_j\le 1,\qquad |w_j|\le 1.
$$
The $2m$-th forward difference of the monomial of degree $2d$ vanishes for $0\le d<m$. Evaluate it at $-m$, divide by $m^{2d}$ and move the central term to the other side. [CentralRule](CentralRule.lean) and [SampleRule](SampleRule.lean) obtain
$$
\sum_{\substack{0\le j\le 2m,\ j\ne m\\\mathrm{nodes}}}
 w_j\frac{z_j^{k+d}}{z_j^k}=0^d.
$$
The sum counts each positive node twice. The weights have signs. The maximum error at the nodes is amplified by at most $2m^{2k+1}$, by [SampleCost](SampleCost.lean).

For the overlap matrix $D$, use the [positive chirality block](SourceBlock.lean) and [square-root determinant magnitude](ChiralVacuum.lean). Each evaluation uses strength $z_j^2$. Evaluate the empty probe and, for each pair of site-colour marks, the difference with both marks, the first only, the second only and neither. On each gauge field of positive weight the empty probe either vanishes or equals the complementary magnitude times $z_j^{\dim\ker D}$. The mixed difference either vanishes or has that same dependence with the projection minor as an additional factor. A nonzero minor requires at least four modes. [SampleSector](SampleSector.lean) extracts the empty weight with $k=0$ and the oriented two-mark weight with $k=4$, including mixed and singular kernels. [SampleLinks](SampleLinks.lean) passes the exact identities under the original link integral for every real coupling.

[SamplePair](SamplePair.lean) proves equality with the physical pair on the separated domain once the period covers twice the test box. It uses the original two sums over the doubled cover, both colour sums, the factor $(Za)^2$ and the P divisor. No test-dependent source strengths or inverse small singular values are needed.

## Finite depth

Replace the sign in every probe by the same binomial truncation of depth $d$. [MagneticCut](MagneticCut.lean) bounds the operator error on gauge support by $512(1023/1024)^d$. [CutPrecision](CutPrecision.lean) propagates it through the square-root magnitudes. [FiniteGrid](FiniteGrid.lean) controls the entire undivided table. The remaining integrations still use the continuous product Haar measure and the prescribed collar.

For $0<q\le1/2$, [UniformGrid](UniformGrid.lean) supplies a universal integer $K>0$. Fix any nonzero nonnegative separated reference pair $F,G$. At all sufficiently late cutoffs, simultaneously for every period covering twice the test box with $\beta\le n^2$, every $\ell\ge0$, $d\ge K(V+\ell)$ and **every** separated complex pair $f,g$, one has
$$
|\mathrm{finitePair}(f,g)-\mathrm{pair}(f,g)|
\le 4q^{V+\ell}\|f\|_{0,0}\|g\|_{0,0}|\mathrm{pair}(F,G)|.
$$
Here $\|\cdot\|_{0,0}$ is the zeroth Schwartz seminorm. The finite pair uses its own sampled, truncated denominator. [GridPositive](GridPositive.lean) gives relative error $4q^{V+\ell}$ for each fixed nonnegative separated pair and includes the zero cases. The cutoff threshold in that assertion can depend on the pair.

[GridTests](GridTests.lean) transfers all three physical tests with their original quantifiers. [GridLimits](GridLimits.lean) proves equality of the sets of simultaneous limits on the same admissible selection, in either direction. Convergence of the reference pair supplies boundedness when passing from the sampled table back to the exact law. Neither the existence of those limits nor a uniform lower margin is assumed in the equivalence or established by it.
