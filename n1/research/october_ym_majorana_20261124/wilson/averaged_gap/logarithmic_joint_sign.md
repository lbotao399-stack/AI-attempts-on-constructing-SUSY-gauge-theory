# The signed two-block mean at logarithmic Wilson coupling

Take cubic thermal tori of fine side $N$ admitting the two centered October blocks, with the original fixed patch and branch hypotheses. Integrate the final gauge links. Fix $K,b>0$, set the Wilson inverse coupling to $\beta=4\log N/K$ and the first outgoing stiffness to $z_1=b\beta$. Let the dimensionless bare mass $m_N$ tend to zero. Under the original Wilson and October factors times the absolute joint Pfaffian of the fine and intermediate Majorana variables, write $p_-$ for the probability that this Pfaffian has negative normalized orientation. For every $d>0$ and all sufficiently large $N$,
$$
p_-\le C_d N^{-d}.
$$
The normalized **signed** mean of $\operatorname{Re}L_2$ exceeds $I/72$ for sufficiently large $N$. This includes any prescribed mass of order $1/\log N$ tending to zero. The estimate below takes the union over every block of the torus.

## Local probability of a block containing no good cell

Use the [original good-cell test](absolute_joint_mean.md). A fine test fails if some plaquette in the enclosing patch has chord greater than $\epsilon/2$. An outgoing test fails if one of the 216 internal intermediate bonds has chord error greater than $\eta=\kappa/64$ from its own genuine tagged prediction. Each fine plaquette is in at most $(D+1)^4$ enclosing patches, with $D$ fixed by the source. The internal intermediate bonds of different nine-cells are disjoint.

Fix an integer $R$ larger than the patch width in nine-cell units. Partition each final-coordinate circle into intervals of integer lengths between $R$ and $2R$, once $N/9\ge R$. Use the resulting rectangular blocks. In a block having no good cell, assign every cell whose fine test fails to one offending plaquette, and assign every remaining cell to one offending intermediate bond. A fine failure costs Wilson energy at least $\epsilon^2/8$ per distinct plaquette and an outgoing failure costs noise price at least $\eta^2/2$ per distinct bond. Thus the sum of their unnormalized exponents is at least $\beta A R^4$, where
$$
A=\min\left(\frac{\epsilon^2}{8(D+1)^4},\frac{b\eta^2}{2}\right)>0 .
$$

Vary all fine links internal to a rectangular enlargement containing the target fine plaquettes and all their bonds. Its collar has fixed width independent of $R$. Vary the following intermediate links:

1. All internal intermediate bonds used by the target tests.
2. Every output bond whose predictor, connector or bond-tag probabilities can change when the variable fine links change.
3. Every output bond incident to a site whose frame or site-tag probabilities can change.

The fixed October patch and finite connectors place these links in a further fixed collar. There are at most $C_0R^4$ variable fine links and internal fine plaquettes of each kind, at most $C_1R^4$ variable intermediate links, and at most $C_\partial R^3/2$ crossing fine plaquettes containing a variable link. The constants depend only on the fixed geometry. For example, the last count is bounded by a constant times the number of sites within one fine bond of the box boundary, since each bond is in six plaquettes. Take $N$ large enough to embed the enlarged blocks; a box straddling a periodic seam uses the same counts.

Hold the other gauge links and unaffected site tags fixed. Keep the remaining site tags and the variable bond tags in the integration. All exterior Wilson and remaining noise factors are common to numerator and denominator. The second kernel integrates to one. The first heat-weight denominator for each outgoing bond is a constant. The joint Pfaffian $P$ depends on the links and the mass; the tags enter the gauge weights. On taking absolute values of $P$, the no-good-cell numerator is bounded above by $e^{-\beta AR^4}$ times the local product-Haar integral of $|P|$ with those common exterior factors. Indeed one may discard the other nonnegative prices and sum the remaining normalized tag probabilities.

For a lower bound on the denominator, put the variable fine links in fundamental angular caps of radius $r_0$ around the identity. An internal plaquette has chord at most $4r_0$ by telescoping its unitary factors, and price at most $8r_0^2$. Every crossing plaquette costs at most two. Conditional on the fine links and the genuine tags, put each variable intermediate link in the angular cap of radius $r_1$ around its own prediction. Each such price is at most $r_1^2/2$. Choose $0<r_0,r_1\le\pi/2$, independent of $R,N$, such that
$$
8 C_0 r_0^2+\frac{b C_1 r_1^2}{2}\le\frac A4 .
$$
The integrand on these caps loses at most $\exp[-\beta(AR^4/4+C_\partial R^3)]$ from the variable Wilson and noise weights.

Apply the [one-link Pfaffian degree and Haar-cap inequality](joint_pfaffian_boxes.md#degree-of-the-full-joint-pfaffian-in-one-link) first to the intermediate links. With exterior data fixed, $P$ has quaternion degree at most 24 in each such link. Each cap integral recovers at least $c_{24}(r_1)$ times its full Haar integral, uniformly in the prediction center. At this point the integrand no longer involves the variable tags, so all their normalized probabilities sum to one. Apply the inequality to each variable fine link, where the degree is at most 48. The resulting lower bound contains precisely the same unrestricted integral of $|P|$ as the numerator bound. The comparison holds before division, including exterior specializations where that integral is zero. Consequently the probability that this block has no good cell is at most
$$
C_R\exp\!\left[-\beta\left(\frac{3A}4R^4-C_\partial R^3\right)\right],
\qquad
C_R=c_{48}(r_0)^{-C_0R^4}c_{24}(r_1)^{-C_1R^4}.
$$
In particular no independence between cells and no pointwise lower bound on an individual tag likelihood are required.

## A single good cell bounds the whole block at small mass

At zero mass let $J_0$ be the real joint quadratic form restricted to one block, retaining its internal fine bonds. On a fine spinor $x$ and intermediate spinor $y$ it is the sum of the internal fine Wilson energy $W$, the squared residual $B^2=\|Q_1x-\sqrt3\,y\|^2$, and $\|Q_2y\|^2$. If one cell is good, its internal form bounds the squared joint norm there with coefficient $c=121997/4104000$. Splitting the form into halves gives $W,B^2\le2J_0$ and bounds the squared norm at any one fine site of this good cell by $2J_0/c$.

There are at most $M=(18R)^4$ fine sites in the block, each connected to that site by an internal path of length at most $\ell=4(18R-1)$. The reverse triangle inequality on the unitary transports and Cauchy–Schwarz along each path give
$$
\|x\|^2\le (4M/c+8M\ell)J_0,\qquad
\|y\|^2\le\tfrac23(\|x\|^2+B^2).
$$
Thus the massless joint form bounds the squared norm of all its variables by the positive coefficient
$$
\alpha_R=\bigl[\,4/3+(5/3)(4M/c+8M\ell)\,\bigr]^{-1}.
$$
If every block contains a good cell, add the nonnegative fine bonds between blocks. A bare mass $m_N\ge-\alpha_R/2$ leaves $\operatorname{Re}\mathcal L\ge(\alpha_R/2)I$ for the physical joint matrix $\mathcal L$. Its oriented charge-normalized Pfaffian is positive by accretive homotopy. The actual first Schur substitution then also gives $\operatorname{Re}L_2\ge(\alpha_R/2)I$.

For the specified $d$, choose $R$ so large that $(4/K)(3AR^4/4-C_\partial R^3)>4+d$, then keep $R$ fixed. The mass hypothesis eventually gives $m_N\ge-\alpha_R/2$. There are at most $N^4$ blocks. The union bound proves the claimed estimate for $p_-$ and the same failure bound for the sampled lower estimate with this $\alpha_R$. The [gauge-orbit bound](gauge_orbit_mean.md) now gives the stated signed-mean conclusion, since $p_-<127/3571$ eventually. Positive masses tending to zero only increase the tested fine form; the first-inverse real part remains nonnegative. The lower bound $1/72$ here concerns the signed mean, while the configuration-wise bound uses $\alpha_R/2$.

For the original induced absolute distribution of the final link field, Markov's inequality also gives, for each $0<t<1$, probability at most $C_d N^{-d}/t$ that the conditional negative-sign probability exceeds $t$. This uses only normalization of the second kernel and applies at every second stiffness. Taking $t<127/3571$ gives the signed-mean bound at every final field outside this exceptional set.

[Source-comass bound, inverse moment and separated rows](logarithmic_joint_sources.md) · [Independent AI review of the local integral](log_sign_surgery_review.md) · [Independent AI review of the field and volume hypotheses](log_sign_surgery_second_review.md)
