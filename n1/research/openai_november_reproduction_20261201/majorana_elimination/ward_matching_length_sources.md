# Full matching distance at every Majorana source degree

Wilson–Majorana B08/C14, [issue 107][issue]. Human operator Li Botao. OpenAI Codex, input `dac7fba3`. The [November QCD Grassmann elimination][qcd] acts on the entire marked polynomial, and the [November chiral comparison][chiral] divides by the same vacuum as the marks. Here $p_R$ is the undivided, charge-normalized Majorana integral at an ordered list $R$ of $2k$ individual fine spin-color coordinates. Use the physical antiperiodic time seam, the signed vacuum $Z_m$, the original Wilson plaquette energy $E$, the bare cap $|m|\le1/2592$ and stiffness $\beta=4\log N/K$ with fixed $K>0$.

Take $u=13/10$ from the [all-period angular estimate](ward_angular_thinning.md#gauge-rotations-at-the-outer-ends-of-the-fourteen-arms). Fix $0\le b<u$, $m\ge-b/\beta$ and $0<\gamma<u-b$. Let $e^\alpha=1+m+(b+\gamma)/\beta$. Give sites their periodic maximum-coordinate distance and let $L_*$ be the minimum, over all perfect matchings of the list, of the sum of the paired site distances. Uniformly on the sufficiently large periods $3\mid N$, at *every* degree $1\le k\le6N^4$,
$$
              \frac{1}{Z_m}\int e^{-\beta E}|p_R|\,dU
                     \ \le\ C^k e^{-\alpha L_*}.
\tag{1}
$$
The constant depends on the strict choices $b,\gamma,K$. Bounded gauge coefficients multiply (1) by their suprema. Coincident sites retain their actual spin and color coordinates; identical Grassmann coordinates give zero by alternation.

## A tilt for a full determinant

Split the $2k$ external coordinates into two lists of size $k$. Let $L_I$ be the minimum bipartite matching cost for this split, with $I$ the first list. There is a real function $f$ on sites, 1-Lipschitz in the periodic maximum-coordinate distance, with $\sum_{i\in I} f(x_i)-\sum_{j\notin I} f(x_j)=L_I$. Indeed an optimal assignment defines an integer flow on the complete metric graph of its sites. Any cheaper integer flow gives a cheaper assignment by removing cycles and shortcutting paths. In its residual graph retain all metric arcs and put a reverse arc of negative cost on each used arc. A negative cycle would improve the flow by one unit. The negatives of shortest distances from an added source with zero arcs give $f$ with equality on every used arc. Common sites may first cancel supply against demand there. Extend $f$ to the real periodic torus by the minimum of $f(x_i)+\operatorname{dist}_\infty(x,x_i)$.

Convolve this extension with the periodization of the product of four real Laplace densities $e^{-|y|/R_0}/(2R_0)$ of width $R_0=64/\alpha$, obtaining $f_{R_0}$. The uniform difference is at most $4R_0$. The gradient of the extension has sum of absolute components at most one almost everywhere. Its convolution has the same bound; differentiation under the convolution is valid for this Lipschitz extension. For a coordinate displacement of magnitude at most one the density ratio is between $e^{-1/R_0}$ and $e^{1/R_0}$, also after periodization.

At a site let $t$ be the largest absolute component of the smoothed gradient, attained on axis $j$ with sign $\sigma$. For the unsmoothed gradient the function $1-\sigma\partial_j f$ is nonnegative, dominates each $|\partial_i f|$ for $i\ne j$, and has smoothed value $1-t$. Comparing the shifted and unshifted convolutions gives a change of at most $(e^{1/R_0}-1)(1-t)$ in each smoothed gradient component along any such segment; for $j$ compare $1-\sigma\partial_j f$ itself. If $t=0$ either sign at a maximizing axis suffices. Every forward or backward absolute increment of $f_{R_0}$ in axis $i$ is at most one and at most $|\partial_i f_{R_0}|+(e^{1/R_0}-1)(1-t)$ at the base point. The power series of the exponential gives
$$
 \sum_{i\;\mathrm{axes}}(e^{\alpha|\partial_i f_{R_0}|}-1)
 \le \frac{e^{\alpha t}-1}{t}
 \le e^\alpha-1-\frac{\alpha^2}{2}(1-t),
$$
using the limiting quotient at zero. Replacing the derivatives by the larger absolute edge increments costs at most $4\alpha e^\alpha(e^{1/R_0}-1)(1-t)\le\alpha^2(1-t)/2$ for $0<\alpha\le1$, as holds here. Thus at each site the sum over the four axes of the larger of the two absolute exponential edge errors $|e^{\alpha\Delta f_{R_0}}-1|$ is at most $e^\alpha-1$. The same is true with reversed sign.

Conjugate the Wilson matrix by multiplication by $e^{\alpha f_{R_0}}$. For each output site apply weighted Cauchy in the four axes using those four error maxima as weights, omitting zero weights. Within one axis the two Wilson projectors have orthogonal spin ranges. After summing output sites, each input site on that axis pays at most its maximum reverse error times its squared input norm, since the two input spin projections are complementary and the link transport acts on color. The operator norm of the conjugation error is at most $e^\alpha-1$. The smoothed tilt in an external determinant therefore retains the sharp one-axis rate at an exponent cost at most $2k\alpha\,4R_0=512k$.

## Restoring the signed Pfaffian

Use the [positive comparison and signed cofactor proof, (2)–(3)][signed] with $d=u/\beta$, marked-site projector $P$, marked-site count $v$ and auxiliary Wilson matrix $A=D_m+dP$. Its charge-normalized Pfaffian $p_{\rm aux}$ is positive. The auxiliary law assigns simultaneous specified marked rectangles probability at most $e^{-c_*\sum_B |B|}$ with a volume sum over those rectangles. Choose $\theta,\eta>0$ with $(1-\theta)u-\eta=b+\gamma$. The preceding tilt leaves real part at least $H=\theta W+(\eta/\beta)I$, where $W$ is the covariant half-Laplacian. The diagonal of $H^{-1}$ at each spin-color site is uniformly bounded by the donor's four-dimensional heat bound.

Let $A_z=A-zdP$ and $F(z)=\operatorname{Pf}(C A_z)/\operatorname{Pf}(C A)$, with $C$ the onsite unitary charge matrix in these Pfaffians. For a split $I$, expand $F(z)^2$ times the $k$-by-$k$ cross determinant of $(C A_z)^{-1}$ as in the [all-degree bordered comparison](all_period_clipped_normalization.md). This is the coefficient of $k$ distinguished rank-one updates in a determinant, with internal diagonal updates indexed by subsets of the $12v$ marked coordinates. In each resulting minor of $A^{-1}$ an internal coordinate occurs on both sides, so its tilt cancels. The external tilt supplies $e^{-\alpha L_I+512k}$. The unitary charge conversion stays on its own site. The determinant Gram bound costs at most $C_1^{k+|J|}$ for $|J|$ internal coordinates, using the bounded diagonal costs and the tilted inverse contracted between $H^{1/2}$ factors. Thus on $|z|\le2$ the full cross determinant multiplied by $F^2$ costs at most $C_2^k e^{-\alpha L_I+C_3dv}$.

The Pfaffian of the source contraction is the signed sum of all such cross determinants with the row-partition factor $2^{-k}$: a given perfect pairing is counted $2^k$ times, once for either choice of first end of each edge. There are $\binom{2k}{k}$ splits and $L_I\ge L_*$. The [minimum-modulus circle][signed] has radius in $(1,2)$ and $|F|\ge e^{-C_4dv}$. Divide out one $F$ on that circle. The remaining Pfaffian times $F$ is the undivided complementary polynomial in $z$ divided by $p_{\rm aux}$, so the maximum principle gives the physical bound at $z=1$ even at a kernel. Its cost is $C_5^k e^{-\alpha L_*+C_6dv}$, with $C_6$ independent of the source degree. The donor's marked-rectangle exponential moment is $1+O(e^{-c\beta^2})$ at this fixed coefficient, and $Z_{\rm aux}/Z_m=1+O(e^{-c\beta^2})$. Integration proves (1).

## Complete weighted source sum

Give coordinate $i$ a nonnegative weight $w_i$ with total at most $T$. For each increasing blade $J$ weight its absolute integrated coefficient by $\prod_{i\in J} w_i$. The elementary symmetric function of degree $2k$ is at most $T^{2k}/(2k)!$. Equation (1) sums over all nonempty blades in signed-vacuum units to at most $\cosh(\sqrt C T)-1$.

Suppose the selected blades have odd degree in each of $2r$ pairwise disjoint designated source slots and every allowed exit from each such slot has distance at least $D$. Every pairing has at least $r$ exiting edges and $L_*\ge rD$. Consequently the whole parity sector, with all allowed additional even or odd contacts, has weighted absolute sum bounded by
$$
                  [\cosh(\sqrt C T)-1]e^{-\alpha rD}.
$$
For $D\ge\rho N-O(1)$ with $\rho>0$, $r\ge1$ and fixed $T$, polynomial rescaling in $N$ preserves its zero limit. Consequently, if a signed physical source sum under these support and weight hypotheses, with at most one fixed polynomial overall normalization, has a nonzero limit along all required cutoffs, then $\liminf_{N\to\infty}(-\beta m)\ge13/10$: a subsequence above $m=-b/\beta$ for any $b<13/10$ would have zero limit. This conclusion uses no lower bound on the Ward determinant. A nonzero physical odd-source limit on a critical mass trajectory remains open.

Human operator Li Botao. OpenAI Codex calculation with internal OpenAI Codex collaborator `transfer_review`, who supplied the all-degree bipartite tilt, its sharp four-direction smoothing estimate and the common-circle restoration. Distinct internal OpenAI Codex reviewer `scope_review` checked the smoothed gradient, both Schur sums, the Pfaffian expansion and the disjoint-slot hypothesis.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[signed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
