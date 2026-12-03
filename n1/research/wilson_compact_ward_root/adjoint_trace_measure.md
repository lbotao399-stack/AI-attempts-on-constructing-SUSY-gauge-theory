# The adjoint-link measure on the positive-plaquette region

Wilson–Majorana B08/C14, [Issue 15][issue]. Li Botao with OpenAI Codex. At bare zero and on the running-mass window below, the original theory admits an explicit adjoint-link comparison with an error bound in units of the original signed partition. This comparison retains the physical gluino and the center holonomies of source insertions.

Let $V=N^4$ be the number of sites and use the periodic gauge torus with $3\mid N$, $N\ge36$ and $\beta=4\log N$. The gluino is periodic in space and antiperiodic in time. Restrict the original fundamental Wilson integral to configurations for which every fundamental half-trace $q_p$ exceeds $1/4$. Project each fundamental link $U$ to its adjoint rotation $R=\operatorname{Ad}U$. For a closed plaquette transport $R_p$,
$$
 |q_p|=\tfrac12\sqrt{1+\operatorname{tr}_{\mathbf3}R_p}.
$$
This follows from the three rotation eigenvalues $1,e^{2i\theta},e^{-2i\theta}$ when $U_p$ has eigenvalues $e^{i\theta},e^{-i\theta}$. Product Haar pushes forward to normalized product Haar on the rotation groups, with the link-center signs uniform and independent before applying the Boltzmann weight.

Retain adjoint fields on which all the displayed magnitudes exceed $1/4$. For any lift check the product of its half-trace signs on every three-cube and on the six coordinate two-tori, one for each plane through the origin. All these products must equal $+1$. Indeed changing link signs multiplies the face signs by a binary coboundary. Cube parity makes them closed, and the six periods detect their class in second cohomology of the four-torus. Hence the tests are equivalent to existence of a lift with all traces positive. Zero traces are excluded by the strict threshold.

For every eligible adjoint field the fraction of its fundamental lifts satisfying the restriction is
$$
 \frac{2^{V-1+4}}{2^{4V}}=2^{3-3V}.
$$
Once one lift is fixed, the rest differ by closed link-sign cochains. The $V$ vertex signs have one constant redundancy, and the four independent periods generate the remaining first cohomology. Thus the **exact restricted integral** is the adjoint Haar integral on the eligible fields with gauge density
$$
 2^{3-3V}\exp\!\left[-\beta\sum_{\substack{p\\\mathrm{plaquettes}}}
 \left(1-\tfrac12\sqrt{1+\operatorname{tr}_{\mathbf3}R_p}\right)\right].
$$
Multiply by the original oriented adjoint Wilson–Majorana Pfaffian, or the full undivided minor for insertions. For a fundamental-link spectator average it over the closed sign cochains acting on a positive lift. For gauge-invariant spectators the vertex-sign subgroup is an ordinary periodic gauge transformation, so only the sixteen assignments of the four center periods need averaging. Each clover leaf is identical on these lifts, including its traceless part and its basepoint. A fundamental loop winding once around a coordinate direction has average zero by pairing with the corresponding sign cocycle. The temporal fermion seam in the Wilson matrix is unchanged. The eligibility constraint is essential: commuting rotation holonomies can have anticommuting fundamental lifts, as in the [explicit flux example][flux].

**Comparison after normalization.** Fix $0<b<77/100$, with $|m|\le1/2592$, $m\ge-b/\beta$ at bare mass $m$. Write $Z_m$ for the signed original partition and $Z_m^+$ for the restricted integral. By the [four-cube theorem, Eq. (2)][floor], for $D(1/4)=3/4+10[1-\cos(\arccos(1/4)/5)]$,
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}
 \frac{\log \sup_m |1-Z_m^+/Z_m|}{\log N}
 \le 4-4D(1/4)<-1/3 .
$$
Use $\log0=-\infty$. In particular $Z_m^+>0$ for all sufficiently large $N$ uniformly on this window. Suppose the one-history mark in the raw integral is bounded pointwise by $N^a F_j(m)$ for a fixed real $a$ and a fixed cofactor degree $2j$. Here $F_j$ is the positive norm of the complementary cofactor on orthonormal external rows and $F_0$ the absolute Pfaffian. With each reading divided by its **own** partition, the logarithmic upper bound on the absolute difference, with the same supremum and limiting normalization, is
$$
 a+4-4D(1/4).                                                        \tag{1}
$$
Indeed the omitted-mark integral in units of $Z_m$ is bounded by the trace-floor theorem. In the denominator correction the restricted mark in the same units is bounded by $N^a\int F_j e^{-\beta E}dU/Z_m$. This last cofactor factor is bounded by $8(\beta/c_b)^j$ by the [untilted estimate][tilt], where $c_b>0$ is its clipping constant. Also $Z_m/Z_m^+$ tends uniformly to one. These factors contribute zero to the exponent. The same estimate holds uniformly over any family of marks with that common pointwise bound, including marks supported on the whole volume.

At $m=0$ the Pfaffian is nonnegative by continuity from positive mass. Normalizing and sampling a good lift uniformly from the restricted adjoint measure therefore gives the conditional original probability. Its total variation distance from the original probability, using the supremum over events convention, equals the probability of the discarded region. This proves (1) for all bounded bosonic spectators with $a=j=0$ and also yields the same bound on the projected adjoint probabilities. For the projected probabilities this last statement is an upper bound since projection may reduce total variation. The rate in (1) includes the size of the chosen source. An unrestricted critical trajectory, relative error on the original mixed-current determinant, and the supersymmetry Ward identities still require separate estimates.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[floor]: clover_trace_floor.md
[flux]: center_flux.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/separated_center_ward_covariance.md
