# Independent audit of the signed plaquette-star mass window

OpenAI Codex, independent scientific review, 29 November 2026. For $g_N^2=K_0/\log N$, $\beta=4/g_N^2$ and any fixed $K_0>0$, the signed center and sparse-source estimates extend throughout $-g_N^2/720\le m\le1/2592$ at all sufficiently large original periods. The statement includes all spin signs, all absolute coordinate minors, complementary comasses and independent heterogeneous plaquette couplings of absolute value at most $\beta$ in the local probability argument. The global sector comparison uses the closed twists of the original transfer proof. [Plaquette-star construction](../plaquette_star_window.md)

**Single-link precision.** Conditional on the exterior of one link, write the absolute source density as the Wilson staple times the norm of a complementary tensor. The logarithmic staple is linear in the unit quaternion with coefficient norm at most $6\beta$, also when plaquette couplings are signed or removed. A scalar coordinate minor uses its absolute value as the norm. In the [original planar evaluation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/planar_wilson_link_density.md), multiplication by $(1+|x|^2)^2$ on the quaternion plane produces a tensor polynomial $Q(x)$ of degree at most four, with Gaussian precision $3\beta+4$ after the staple lower bound. The remaining constant is a Gaussian polynomial evaluation bound.

The diagonal of the reproducing kernel of total degree four in the normalized Gaussian plane, as a function of $s=|y|^2$, is $K(s)=3+6s^2-8s^3/3+2s^4/3$. Set $\gamma=73/41$ and $\alpha=2(1-1/\gamma)=64/73$. Then $K(s)\le3e^{\alpha s}$ for every $s\ge0$. For an exact check let $P(s)=[3\sum_{j=0}^{11}(\alpha s)^j/j!-K(s)]/s$, the sum being the exponential Taylor polynomial. Starting with $P,P'$ and successively taking negative Euclidean remainders gives the following Sturm signs:

| Evaluation | Signs | Variations |
|---|---|---:|
| $0$ | $+---+--+---$ | 5 |
| $+\infty$ | $++--++---+-$ | 5 |

Thus $P$ has no positive zero, and $P(0)=3\alpha>0$. Kernel Cauchy–Schwarz at Gaussian precision $\gamma$ bounds the reproducing kernel at $(\sqrt\gamma x,\sqrt\gamma y)$ by $3\exp[(\gamma-1)(|x|^2+|y|^2)]$. Integrating against $\gamma e^{-\gamma|x|^2}d^2x/\pi$ gives

$$
 |Q(y)|e^{-|y|^2}\le3\gamma\int_{\mathbb R^2}|Q(x)|e^{-|x|^2}\,\frac{d^2x}{\pi},
$$

since $\gamma-1<1$. A norming linear functional gives the same inequality in every tensor norm. Translation to the staple's Gaussian center and the original sphere-fiber Haar disintegration therefore bound the conditional density of the transported direction by

$$
 D=3\gamma(3\beta+4)=\frac{219}{41}(3\beta+4),\qquad
 Dg_N^2\longrightarrow\frac{2628}{41}.
$$

**Six forward faces as a check.** In the three fully spatial planes and the three time-space planes, form the two separate stacked least singular values for $I-\operatorname{Ad}U_p$. Each based face has an outer link belonging to that face alone among the six. The [exact two-chord integration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/near_threshold_spatial_box_comparison.md) bounds the lower tail of each squared value times $D$ by $At^2$ at threshold $t$, with $A=3(5/2+\pi/(2\sqrt3))/16$. Capping each at $a=A^{-1/2}$ gives a sum of conditional means at least $4a/3$. Each actual bond belongs to six forward plaquettes; four-edge Cauchy–Schwarz and the half in the Neumann energy give cost $48d$ on a normalized vector of energy $d$. Hence $dD$ can approach $a/36$ from below. The published density $18\beta+24$ gives $d/g_N^2$ approaching $a/2592>1/2112$. The improved density above gives the larger limit $41a/94608$. These checks use no independence of the two triples.

**All 24 quadrants.** Each vertex has six planes with four signed quadrant choices. An outer edge's direction and its unit transverse offset distinguish its unique signed face in this star. Two outer edges are available per face and at least one is spatial, including on the time-space faces. Each original bond occurs in six unbased geometric squares, with four root corners for each. A rooted telescoping estimate costs four squared edge differences per face and the energy is half their edge sum. Therefore the summed squared stack times the site length squared costs $4\cdot24\cdot2d=192d$. In a Neumann box only interior stars are included, so boundary incidence can only decrease.

For a based adjoint rotation $R_i$ of chord amplitude $a_i=\|R_i-I\|$ and unit axis $n_i$, its squared displacement Gram matrix is $a_i^2(I-n_i n_i^T)$. The star's least squared singular value is consequently $s_x^2=T-\lambda_{\max}M$ with $M=\sum_{i\ {\rm faces}}a_i^2n_i n_i^T$ and $T=\operatorname{tr}M$. Weight testing directions $n_i$ by $a_i^2/T$. Their average total squared displacement is $T-\operatorname{tr}(M^2)/T\le(T-\lambda_{\max}M)(1+\lambda_{\max}M/T)\le2s_x^2$. For $T=0$ every displacement vanishes.

Fix a candidate axis by conditioning on its own private edge and all data outside the other private edges. Each of the other 23 squared displacements times $D/4$ has conditional distribution function bounded by that of a uniform $[0,1]$ variable because its raw squared chord under sphere probability is uniform on $[0,4]$. Each bound is uniform in the other private edges. Integrate a coordinatewise decreasing test one edge at a time, hence the small-sum probability is bounded above by the probability for the sum of 23 independent uniforms. Only the comparison uniforms are independent. Summing over the 24 possible axes and capping $Ds_x^2$ at $91/5$ gives a conditional mean at least

$$
 H=\frac{91}{5}-\frac{48}{24!}
 \sum_{\substack{0\le j\le9\\\mathrm{inclusion\!-\!exclusion}}}
 (-1)^j\binom{23}{j}(91/10-j)^{24}
 =\frac{11056163048462423827399153253641072480634437591}
 {646300418472124416000000000000000000000000000}>\frac{171}{10}.
$$

The sum follows by integrating the inclusion-exclusion simplex volume for the 23 uniforms. At its upper endpoint the 24-fold union bound is strictly below one. [Exact rational replay](../check_plaquette_star.py)

**Common boxes.** Choose a small fixed $z>0$, put $d=(H-4z)/(192D)$ and take box sides in $[L,2L]$ with $L=\lfloor c z/\sqrt d\rfloor$, $c$ fixed sufficiently small. For a unit low vector of Neumann energy at most $d$, the scalar Poincaré inequality and the norm triangle inequality yield $\sum_{x\in B\ {\rm sites}}|f_x^2-1/|B||\le4L\sqrt d$ for its site norm $f_x$. Thus the mean capped statistic on a low box, extended by zero at its one-layer boundary, is at most $192Dd+(91/5)4L\sqrt d\le H-3z$. The missing fraction is at most $8/L$; the mean on the interior is then at most $H-z$ for large $L$. In each of the $3^4$ residue classes of the box's own integer coordinates the stars have disjoint edges. All the other selected stars are measurable in the exterior of one star's private edges. Iterated conditional Hoeffding therefore bounds the exceptional probability on the whole lattice by $\eta_N=81N^4e^{-c_1 L^4 z^2}$ with fixed $c_1>0$. The argument works also for odd periodic lengths. The good event depends only on the adjoint plaquettes; its deterministic lower bound on $\operatorname{Re}D_W(0)$ holds for all spin seams, which are vertex-sign coboundaries inside each box. The probability estimate also permits fixing all temporal links in advance with this event evaluated at those links.

For fixed $z$ the probability is bounded by $e^{-c_2 D^2}$ eventually. Since

$$
 \frac{720(171/10)\,41}{192\cdot2628}=\frac{2337}{2336}>1 ,
$$

one fixed sufficiently small $z$ gives $b=m+d\ge c_3 g_N^2$ throughout the asserted mass interval. For threshold approach take $z=B D^{-1/6}$: $L^{-1}/z\to0$, $L^4z^2\ge c_4 B^6D$ eventually, and any prescribed polynomial tail follows by choosing fixed $B$ sufficiently large. Then $d=H/(192D)-BD^{-7/6}/48$. A positive margin of order $D^{-7/6}$ is obtained by reserving any fixed additional positive multiple of $D^{-7/6}$ in the mass lower endpoint.

**Propagation.** Apply the exceptional probability under the absolute weight of the *same* coordinate coefficient or comass appearing in the numerator, including all heterogeneous removals or signs. Thus its full absolute integral is at most $(1-\eta_N)^{-1}$ times its good absolute integral. On the good set every vacuum orientation is positive, a $2l$-insertion comass is at most $b^{-l}$ times its vacuum, and comparing spin Pfaffians through degree $\lfloor (N-1)/2\rfloor$ in the Chebyshev trace gives log error at most $384N^3e^{-Nb/16}/b$. The [signed tilted inequalities](tilted_absolute_sources.md) and [closed twist comparisons](twisted_sectors.md) now use these replacements directly. Normalized October transitions preserve the unmarked integrals. The specified likelihoods and their mass derivatives use their previously proved absolute-source/likelihood bounds; an arbitrary postselection requires its signed normalization. Fixed mass derivatives retain the original polynomial costs of the mass insertions.

If a coordinate term has two time-separated clusters, each of odd degree, every pairing contains a cross-cluster inverse. On the common good set, conjugation in periodic time at $\log(1+b/4)$ perturbs two time hops by at most $b/2$. This yields a factor $(2/b)e^{-\mathrm{dist}\log(1+b/4)}$ on one cross pair, and the other pairs each cost at most $1/b$. The exceptional probability under this minor's own absolute law preserves the entire separation factor after integration. Polynomially many fixed-degree terms, bounded gauge coefficients and $\mathrm{dist}\ge\rho N$ therefore imply the necessary condition

$$
 \limsup_N \frac{m_N}{g_N^2}
 \le -\frac{41H}{192\cdot2628}<-\frac1{720}
$$

on any sequence with a polynomial lower bound on the modulus of this physical channel. Indeed any violating subsequence allows a fixed $z$ giving $b\ge c g_N^2$, contradicting that lower bound. The condition concerns visibility of a separated channel. The signed numerator and denominator of the Ward ratio may both be suppressed.
