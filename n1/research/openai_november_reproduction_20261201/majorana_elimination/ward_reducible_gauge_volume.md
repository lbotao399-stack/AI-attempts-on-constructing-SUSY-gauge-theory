# How much of the Wilson integral admits a transported colour axis?

Wilson–Majorana B08.3.3, [Issue 107][issue], PR 268 input [c09cef3a][input]. Li Botao, human operator. OpenAI Codex, calculation. The November QCD definition `Transported` starts from the density times the original marker. Chiral SU(5) `Roll.paid` evaluates the marked integral with its own partition. We apply this prescription to an indicator on the original gauge fields before taking either of the two independent Ward integrals. [QCD source][qcd] · [SU(5) source][chiral]

Let $V=N^4$, $3\mid N$, $N\ge36$, and $\beta=4\log N$. For a positive link $e=(x,y)$ let $U_e$ transport from $y$ to $x$. Let $\mathcal T_\rho$ consist of fields for which some unit adjoint colour vector $n_x$ at every site has
$$
 \frac1{4V}\sum_{\substack{e=(x,y)\\\mathrm{positive\ links}}}
       |n_x-\operatorname{Ad}(U_e)n_y|^2\le\rho^2.
$$
The same result holds for a field of **unoriented lines**: minimize each squared discrepancy over both signs of $n_y$. These events are gauge invariant and measurable by compact minimization. They include arbitrary torus phases and fundamental center lifts. The root-mean-square condition permits individual links of order-one discrepancy.

Write $E$ for the full fundamental Wilson energy, $p_m$ for the oriented charge-normalized thermal Pfaffian and $Z_m$ for its full signed integral. At either fixed mass $m=-1/2,-1/2592$ there is a constant $C_m$ independent of $N,\rho$ such that, for $0<\rho\le\beta^{-1/2}$,
$$
 e^{-C_mV}(\rho\sqrt\beta)^{6V}
 \ \le\ \frac{\int_{\mathcal T_\rho}|p_m|e^{-\beta E}\,dU}{Z_m}
 \ \le\ e^{C_mV}(\rho\sqrt\beta)^{6V}.                              \tag{1}
$$
The lower bound already holds with $\max(p_m,0)$. The upper bound holds throughout $-1/2\le m\le1/2592$ with a common constant. The Haar measure is probability measure on every original link. In particular, for fixed $s>1/2$ and $\rho=\beta^{-s}$ the logarithm in (1), divided by $V\log\beta$, tends to $-6(s-1/2)$. At $\rho=N^{-4}$ its logarithm divided by $V\log N$ tends to $-24$.

## A triangular set of plaquettes on the periodic lattice

Use an open spanning tree with root zero and paths that traverse the four coordinates in increasing order. Its edges have identity link in tree gauge. Conditional on the tree links, transformation into this gauge left- and right-translates each of the other $3V+1$ links, which therefore retain independent Haar measures before the action is inserted.

For an internal non-tree link in direction $\mu$ based at $x$, let $j$ be the largest higher coordinate with $x_j>0$. Assign the plaquette in plane $(\mu,j)$ on its lower $j$ side. The two $j$ edges are tree edges. The parallel $\mu$ edge has its sum of higher coordinates reduced by one. In each direction keep the wrapping edge with zero transverse coordinates. For every other wrapping edge choose a nonzero transverse coordinate and assign the plaquette to its predecessor in that coordinate. The other two edges of this face are internal. Order the internal edges first, followed by the wrapping edges in increasing transverse sum. Every assigned face contains its own edge and only earlier edges including the tree and the four retained edges. Faces are distinct. There are $3V-3$ assignments.

For $G=U(1)$ or $SU(2)$ let $z_G(\beta)$ be the Haar integral of one Wilson plaquette factor, with half-trace $\cos v$ at class angle $v$. For $\beta\ge1$ it is at most $C\beta^{-\dim(G)/2}$: use $1-\cos v\ge 2v^2/\pi^2$ on $[0,\pi]$ with radial density $1/\pi$ or $2\sin^2 v/\pi$, respectively. Dropping unassigned positive energies and integrating in reverse order leaves $z_G(\beta)^{3V-3}$. The same integration for circle phases works with either sign of each phase and fixed additive face angles. For the pure $SU(2)$ partition $Z_{\rm g}$ one obtains
$$
 e^{-CV}\beta^{-3(3V+1)/2}\le Z_{\rm g}
       \le e^{CV}\beta^{-3(3V-3)/2}.                                 \tag{2}
$$
For the lower bound take each non-tree link in a fundamental chord ball of radius $c/\sqrt\beta$ about identity. Its Haar mass is at least $c'\beta^{-3/2}$ by the radial density, and on their product $\beta E\le CV$.

## Integration over the colour directions and phases

Cover the unit two-sphere by at most $C/\rho^2$ chord balls of radius $\rho$, by packing disjoint caps of half this radius. Round each $n_x$ to a net point. The root-mean-square discrepancy is now at most $3\rho$ by the triangle inequality in the product of the edge spaces. In the line case keep the sign chosen on each edge before rounding. Sum the upper bounds over the site net choices and, for lines, over at most $2^{4V}$ sign patterns.

Rotate the chosen directions to the third axis. On an edge with a negative sign, multiply on the right by the fixed lift $i\sigma_2$ of a Weyl reflection; Haar is invariant under this operation. In the resulting link matrix the first row is $(\sqrt{1-|z|^2}e^{i\theta},z)$, and the second is $(-\bar z,\sqrt{1-|z|^2}e^{-i\theta})$. The squared discrepancy for the chosen sign is $4|z|^2$. The transverse coordinate $z$ is uniform on the unit disk and $\theta$ is an independent uniform phase: in the two complex coordinates of the unit three-sphere the squared radius of either component is uniform on $[0,1]$ and their phases are independent. Thus $\sum_e|z_e|^2\le9V\rho^2$. The transverse Haar integral is at most
$$
 \frac{(9V\rho^2)^{4V}}{(4V)!}\le(9e\rho^2/4)^{4V}.                 \tag{3}
$$

Put $S=\sum_{e\in p}|z_e|^2$ on a face $p$. Setting $z=0$ gives a product of diagonal phase matrices and the prescribed Weyl lifts or their inverses. On a face with an even number of reflections the half-trace is the cosine of a signed sum of its four phases plus a fixed multiple of $\pi$. The full half-trace differs from this by at most $3S$. Indeed the four diagonal moduli cost at most $S$. Only terms with two or four off-diagonal factors have surviving trace. Their absolute sum is at most $3S/2+S/4$, since each factor has modulus at most one. This argument also applies to inverted edges. On an odd face the base half-trace vanishes. The quaternion chord of each link from its base is at most $\sqrt2|z|$, so the full absolute half-trace is at most $2\sqrt{2S}\le1/2+4S$.

Keep only assigned faces in the gauge action. Each even face retains its original circle factor, and each odd face costs at most $e^{-\beta/2}$, in both cases after paying $e^{4\beta S}$. Every edge occurs in at most six such faces. On the ball (3) the total payment is at most $e^{216V}$. The triangular phase integration gives at most $(C\beta^{-1/2})^{3V-3}$, since $e^{-\beta/2}\le C\beta^{-1/2}$ also on the odd faces. Multiplying (3) by the site covering, phase cost, and inverse of the lower bound in (2) proves the pure Wilson upper bound
$$
 \Pr_{\rm g}(\mathcal T_\rho)
   \le e^{CV}\rho^{6V}\beta^{3V+3}.
$$
The [signed vacuum floor][floor] gives $Z_m\ge(1+m)^{6V}Z_{\rm g}$, and the finite Wilson norm bounds $|p_m|\le (8+m)^{6V}$ on the stated mass interval. This proves the upper half of (1), since $\log\beta\le V$.

For a line field one can also count the plaquettes with odd product of its edge signs. On the event that **some** admissible witness has at least $K$ such faces, the upper bound in (1) gains $e^{-\beta K/4}$. Keep the signs of that witness when rounding its site axes. From every odd face retain $\beta/4$ in the action, including unassigned faces. Each assigned odd face still has $\beta/4$ available for the phase integration since $e^{-\beta/4}\le C\beta^{-1/2}$. The total quadratic error is still bounded by $4\beta$ times the sum of $S$ over all faces. Changing the orientation at a site preserves each plaquette sign. The count concerns the chosen witness and can vary between witnesses.

## Positive vacuum weight within the tube

In tree gauge allow **one** of the $3V+1$ remaining links to range over the full ball of radius $c_m/\sqrt\beta$ about identity. Choose the invariant oriented adjoint unit vector of this rotation, using either measurable orientation; a central link has Haar measure zero. Relative to this now fixed axis, require each of the other $3V$ independent links to have $|z|\le c_m\rho$ and $|\theta|\le c_m/\sqrt\beta$. The tree and distinguished link transport the axis exactly. For $c_m\le1/2$ the entire product belongs to the oriented tube. Its Haar probability is bounded below by
$$
 e^{-C_m V}\,\beta^{-3/2}(\rho^2\beta^{-1/2})^{3V}.
$$
The free choice of the first rotation gives the power $6V$ even at arbitrarily small radius.

Every link in this tree frame is within $C c_m/\sqrt\beta$ of identity. Thus $\beta E\le C_m V$ and the operator norm difference of the Wilson matrices from flat is at most $C c_m/\sqrt\beta$, by the eight directed hops and the adjoint chord bound. At flat links, put $w_\mu=1-\cos k_\mu$ for each thermal Fourier momentum $k$. The squared singular value of the Wilson symbol is
$$
 m^2+2(1+m)\sum_{\mu\;\mathrm{directions}} w_\mu
       +2\sum_{\mu<\nu\;\mathrm{direction\ pairs}} w_\mu w_\nu\ge m^2 .
$$
The flat orientation is positive by continuation from positive mass: all sines would have to vanish for a crossing, and the antiperiodic temporal momentum excludes zero; a temporal momentum of $\pi$ already costs two Wilson units. Choose $c_m>0$ so the perturbation is at most $|m|/2$ also along the shortest paths to identity. The Pfaffian is positive and at least $(|m|/2)^{6V}$ there. Divide by $Z_m\le(8+m)^{6V} Z_{\rm g}$ and use the upper bound in (2). The resulting power is $(\rho\sqrt\beta)^{6V}\beta^{-6}$. This proves (1).

## The two independent Ward integrations

Let $P_{\rm out}$ denote the original undivided numerator with both histories outside the line tube and leave its vacuum normalization at $Z_m^2$. For $\widehat\delta_{\rm out}$ use the same restriction on the Ward denominator. Each physical cofactor with two external rows is bounded by $(8+m)^{6V-1}$ times the product of their norms, including at singular matrices by exterior minors. Write $B_N$ for the sum of the absolute coefficient times the four external row norms in the corresponding determinant, taking their suprema as in the [marked-staple estimate][marked]. Using the union bound under the two independent pure Wilson draws gives, for either determinant,
$$
 \frac{|P-P_{\rm out}|}{Z_m^2}\le B_N e^{CV}(\rho\sqrt\beta)^{6V},
 \qquad
 \frac{|\widehat\delta-\widehat\delta_{\rm out}|}{Z_m^2}
       \le B_N e^{CV}(\rho\sqrt\beta)^{6V}.                            \tag{4}
$$
Restricting **both** histories to the tube gives the exponent $12V$. The complete clovers, centered currents, time $t=N/3$, temporal seam and spatial sum enter $B_N$, which grows at most polynomially for these fixed-source determinants. The mixed terms in (4) have only one tube exponent. Consequently both opposite-sign Cartan examples and all their gauge, centre and Weyl variants can be excluded together with root-mean-square fluctuations $\rho=\beta^{-s}$, $s>1/2$, with the stated absolute error. B08.3.3 still requires a negative upper bound for the unrestricted signed numerator; applying (4) requires a negative margin on the complement exceeding its error.

[Exact finite checks](check_ward_reducible_gauge_volume.py) cover the periodic plaquette elimination, the quaternion expansions with all face parities, and the powers in both partition comparisons. Distinct internal OpenAI Codex reviewer `scope_review` checked the site covering, the free-axis lower bound, the wrapping plaquettes, and the signed scope.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c09cef3a57fa66d6a3a492ef7a251feb0a53cf67
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L165-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[floor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md
[marked]: marked_staple_concentration.md
