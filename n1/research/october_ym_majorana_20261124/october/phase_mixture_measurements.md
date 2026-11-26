# Recovering the convex set of October phase readings

For a finite list of whole separated words let $M_j$ be their ground-space compressions, and write $f_j(\xi)=\xi(M_j)$ on the original compact character space with full-support probability $\mu$. A mixed reading means the expectation of these observables in any probability on this **same** character space. For $d$ measured words its possible vectors form the compact convex hull of $f(\xi)$ in $\mathbb C^d$. Indeed every finite convex combination is given by an atomic probability; integrating a separating real linear functional excludes every point outside the compact hull. Carathéodory's theorem in real dimension $2d$ gives a probability supported on at most $2d+1$ characters for each vector in the hull. [October character representation](phase_character_reconstruction.md)

Let $z\in\mathbb C^d$ be proposed readings. For test coefficients $u\in\mathbb C^d$ with Euclidean norm at most one put
$$
 H_u(\xi)=\operatorname{Re}\sum_{j\;\mathrm{measured\ words}}\overline{u_j}f_j(\xi),
 \qquad l>\max_\xi\|f(\xi)\|_2,\qquad
 Z_n(u)=\int(l+H_u(\xi))^n\,d\mu(\xi).
$$
The $Z_n(u)$ are determined by unselected Wilson integrals. Expand powers of the scalar shift plus the self-adjoint part of $\sum_j\overline{u_j}M_j$, and apply the original finite train limits to each monomial. Each strictly positive moment ratio increases to $l+\max_\xi H_u(\xi)$. In particular the minimum Euclidean error of any **mixture** is
$$
 \lim_{n\to\infty}\ \max_{\|u\|_2\le1}
 \left(\operatorname{Re}\sum_{j\;\mathrm{measured\ words}}\overline{u_j}z_j
      +l-\frac{Z_{n+1}(u)}{Z_n(u)}\right).
$$
For fixed $n$ the ratio is continuous on the closed unit ball, since its denominator is positive. The limiting support function is Lipschitz with constant $\max_\xi\|f(\xi)\|_2$. Dini's theorem gives uniform convergence and justifies the outer maximum. To identify its value, project $z$ onto the compact convex hull. If $z$ lies outside, choose the unit vector pointing from its projection to $z$. The projection inequality makes the supporting linear functional attain exactly their distance there. All other unit-ball vectors give at most that distance by Cauchy–Schwarz. For $z$ in the hull take $u=0$. The finite maxima decrease to this distance. [Formal directional moment theorem](OctoberDirectionalReadings.lean) · [Separate AI review](phase_mixture_measurements_review.md) For a single character, the [joint squared-error test](phase_preparation.md) uses a different polynomial.

**One boundary probability for a mixture.** Fix a desired probability on characters and a compact family of separated central word positions. As in the [compact preparation](compact_phase_preparation.md), take a finite operator-norm net of snapped whole-word compressions. Use the finite atomic probability matching the desired readings on this net with weights $\lambda_i$. For the character at atom $i$ choose its localization polynomial $b_i$ with sufficiently large degree $q_i$ so that the probability with density $b_i^{4q_i}/Z_{4q_i}^{(i)}$ relative to $\mu$ approximates that atom on the net. The polynomial
$$
 G=\sum_{i\;\mathrm{chosen\ atoms}}\lambda_i b_i^{4q_i}/Z_{4q_i}^{(i)}
$$
is strictly positive on the spectrum and has integral one. Choose $L\ge\max G$. For $0\le s\le L$ take the ordinary Bernstein polynomial
$$
 p_n(s)=L^{1/4}\sum_{\substack{0\le k\le n\\\mathrm{binomial\ outcomes}}}
 (k/n)^{1/4}\binom nk(s/L)^k(1-s/L)^{n-k}\qquad(n\ge1).
$$
If $K$ is binomial with parameters $n,s/L$, Jensen's inequality, $|x^{1/4}-y^{1/4}|\le |x-y|^{1/4}$ and its exact variance give
$$
 0\le s^{1/4}-p_n(s)\le
 \bigl(\mathbb E|LK/n-s|^2\bigr)^{1/8}\le L^{1/4}(4n)^{-1/8}.
$$
Consequently $0\le G-p_n(G)^4\le4L(4n)^{-1/8}$. Its normalized fourth power differs from $G$ in $L^1(\mu)$ by at most $8L(4n)^{-1/8}$, since $\int G=1$ and $\int p_n(G)^4>0$. Use the single whole-word polynomial $p_n(G)$ in the bounded empirical preparation. The good raw terms converge to the fourth-power weighting $p_n(G)^4$. The collided terms have bounded integrals and their fraction tends to zero. All finite word choices, coefficients, price thresholds and normalization are fixed before that limit. The finite law has a pointwise positive version, one time seam, and an exterior-only weight. The compact-net argument gives the requested mixed readings uniformly, and compact exhaustion gives a single sequence for the entire hierarchy. The same marginals are obtained by actual reflected [conditioning events](phase_conditioning_on_two_links.md).

**Position derivatives measured on one sequence.** For this probability the continuum table is smooth on the separated domain: apply its bounded character expectation functional to the original operator-norm smooth compression. At step $j$ of the exhaustion choose an October grid spacing $\tau_j\le1/j^2$ and require compact-uniform reading error below $(\tau_j/4)^j/j$ on the enlarged compact position sets. Take the fine mesh beyond that level with $\tau_j/a_N\ge j$. This is an integer by the October subdivision. For every fixed smaller compact and finite list of $r$ coordinate directions all the finitely shifted tuples lie in the enlarged set for large $j$. Applying $r$ source forward differences of physical step $\tau_j$ amplifies this error by at most $(2/\tau_j)^r$. Ceiling rounding commutes with shifts by the integer stride. On the smooth continuum word the divided difference is the integral of the corresponding derivative over the $r$ shift parameters on $[0,1]^r$. Uniform continuity on a fixed compact thickening sends this integral to the desired derivative uniformly. The same stride and the same probability sequence work for every fixed order. For microscopic comparison, the one-site difference uses physical step $a_N$. Its own rooted estimate gives the same derivative conclusion for mixtures: include the prescribed derivative-token words in the finite selection net for the mixed density and retain the differentiated central raw slots in the two-checkerboard estimates. [Microscopic root and transfer](microscopic_phase_derivatives.md)

For any protected link $e$ let $D_e$ differentiate by left multiplication by a fixed one-parameter subgroup of the gauge group. For a smooth test $X$ in the finite box, the original Wilson energy $H$ and inverse coupling $\beta$ give the exact integration-by-parts identity
$$
 \mathbb E_{\mu_W}D_e X=\beta\,\mathbb E_{\mu_W}(X\,D_e H).
$$
The exterior weight is independent of that link. At fixed exterior links differentiate the Haar integral of $X e^{-\beta H}$ under left translation. This proof applies to any measurable exterior preparation, including the conditioning events, whenever $X,H$ are differentiable along the link and the derivatives can be integrated. For the defining Wilson plaquette action the finite-torus functions involved here are smooth. [Exact conditional kernel](compact_phase_preparation.md) · [Wilson energy](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Law.lean)
