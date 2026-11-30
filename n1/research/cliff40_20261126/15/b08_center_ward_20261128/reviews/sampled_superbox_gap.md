# A high-probability gap for the sampled second lift at fixed fine field

Issue 149, Wilson–Majorana B08/C15. Independent calculation by OpenAI Codex for Li Botao, 30 November 2026. Input `1015a85f4b7992342546e25f5847a181864a6283`. For fixed October patch order $J$, take $9\mid N$ and outgoing stiffness $z=4\kappa\log N$ with fixed $\kappa>0$. The outgoing probability at each given fine field $U$ is the original normalized tag sum and product of fundamental link noises. For every fixed $p>0$ there is $g>0$ independent of $U,N$ such that eventually the individual sampled matrix obeys
$$
 \operatorname{Re}L_2(U,V;m)\ge gI,\qquad
 \|L_2(U,V;m)^{-1}\|\le 1/g
$$
with probability at least $1-N^{-p}$, simultaneously for $|m|\le\min(g,1/49)$. The explicit calculation uses positive source cutoffs $\epsilon_f\le1/1024$, $\epsilon_p\le1/2048$ satisfying the original branch hypotheses. A closed uniqueness margin suffices for the existence statement below. In particular for any fixed $D$ the same event covers $|m|\le D/\beta$ eventually along $\beta\to\infty$. [Source predictor-path estimate](quantitative_predictor_paths.md) · [Original tag and noise law][kernel]

**Fundamental noise.** At fixed fine field and tag the positive oriented intermediate noises $V_eP_e^{-1}$ are independent, with common Haar density proportional to $\exp[-z(1-\cos\theta)]$ for quaternion eigenangle $0\le\theta\le\pi$ and predicted link $P_e$. Its fundamental chord squared is $2(1-\cos\theta)$. At $z\ge1$ integrate the normalized Haar angle density $(2/\pi)\sin^2\theta$ on $[0,z^{-1/2}]$. There $\sin\theta\ge2\theta/\pi$ and $z(1-\cos\theta)\le1/2$. The noise normalizer is therefore at least $8e^{-1/2}z^{-3/2}/(3\pi^3)$. A given edge has chord exceeding $1/128$ with probability at most
$$
 \frac{3\pi^3\sqrt{e}}{8}\,z^{3/2}
 \exp\left(-\frac{z}{2\cdot128^2}\right).
$$
Here $e$ in $\sqrt e$ is the exponential constant. A final cell is good when all $4\cdot2\cdot3^3=216$ internal intermediate edges have chord error at most $1/128$. Its failure probability is at most 216 times the displayed bound, which is at most $N^{-\kappa/16384}$ eventually. Internal intermediate edges of distinct final cells are disjoint. Their good-cell events are independent at a fixed tag. Inversion of an edge does not change its fundamental chord error, by bi-invariance. [Haar angle and original physical path orientation][noise]

Choose an integer $A\ge1$ with $\kappa A^4\ge16384(p+4)$. Partition each final-coordinate circle into intervals of lengths between $A$ and $2A$, possible as soon as $N/9\ge A$. A resulting rectangle of final cells contains at least $A^4$ cells. Its probability of having no good cell is at most $N^{-\kappa A^4/16384}$. Taking the union over at most $N^4$ rectangles gives failure probability at most $N^{-p}$. All bounds are uniform in $U$ and the tag. No independence between the site or bond tags is required. The matrix-gap event is observable in $(U,V)$ and contains this good event on the enlarged tagged probability space, so it has the claimed probability after marginalizing the tags.

**One good cell in each rectangle.** Put $R=3(J+3)$, $r=R+4$ and $L=24R+3$. For a rectangle let $d$ be the square root of twice the fine massless Wilson kinetic energy in its fine-site rectangle enlarged by $r$ in each coordinate. This contains the fine paths of any good cell in it. Let $B$ be the norm of the first-block residual $Q_1x-\sqrt3y$ on the rectangle. Pass to the cover on the enlarged rectangle, where all local thermal signs are carried by the endpoint trivialization.

In a good cell each actual intermediate bond differs from a true fine path of length at most $L$ by fundamental chord at most $11/256+1/128$. The adjoint error along at most four intermediate bonds is bounded by $8(11/256+1/128)=13/32$. The corresponding fine path comprises at most twenty individually coordinate-monotone parts. Their total length is at most $4L$, giving a transported fine-spinor difference at most $4\sqrt{5L}\,d$ by Cauchy–Schwarz. Each first-block path costs at most $2d$. Write $x_0$ for the fine spinor at the final center of the good cell, and $H=\|(Q_2(V)y)_C\|$ for the norm of its actual outgoing row. Use the path comparison on that row directly. The 81 intermediate endpoints all have weight $1/9$ before averaging their own shortest paths. The sum of the individual first residual norms is at most $9B$. Consequently
$$
 9(1-13/32)\|x_0\|
 \le \frac{9\sqrt3}{81}H+\frac{B}{9}
       +(18+36\sqrt{5L})d,
$$
and hence
$$
 \|x_0\|\le\frac{2\sqrt3}{81}H+\frac{2}{81}B
       +(4+8\lceil\sqrt{5L}\rceil)d .
$$
This is an inequality for the actual sampled row on the event. [Frame cutoff comparison and four-path calculation](quantitative_predictor_paths.md)

Every fine site of the rectangle lies within a coordinate-monotone internal path of length at most $72A$ of its chosen root. The rectangle contains at most $(18A)^4$ fine sites. Write $S=(18A)^2$ and $T=4+8\lceil\sqrt{5L}\rceil+\lceil\sqrt{72A}\rceil$. The fine norm on the entire rectangle is at most $S(\|x_0\|+\sqrt{72A}\,d)$. Contraction of $Q_1$ on complete first cells bounds $\sqrt3\|y\|$ there by $\|x\|+B$. Thus both $\|x\|$ and $\sqrt3\|y\|$ on this rectangle are at most
$$
 \frac{2\sqrt3 S}{81}H+
       \left(1+\frac{2S}{81}\right)B+STd .
$$
At a fine bond, every contributing enlarged rectangle has a site of its original fine rectangle in the coordinate radius-$r$ cube about one endpoint. Since the original rectangles partition the sites, at most $M=(2r+1)^4$ such rectangles contribute. Choose one good row per rectangle. The rows are distinct, the first residuals partition all intermediate sites, and the enlarged kinetic energies have multiplicity at most $M$. Cauchy–Schwarz gives the following valid positive lower coefficient for the massless joint form on all fine and intermediate spinors:
$$
 g=\frac{3}{4M\left[12 S^2/81^2+
              (1+2S/81)^2+2S^2T^2\right]}.
$$
With $m\ge-g$, the extra bare term $m\|x\|^2$ still leaves $g\|y\|^2$. With $m\ge-1/49$ the first lift is invertible by its deterministic lower bound $(2/49+m)I$. Substituting $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ gives the stated Hermitian gap for the sampled $L_2$. Cauchy–Schwarz implies $\|L_2y\|\ge g\|y\|$, and finite-dimensional invertibility gives the inverse bound. Because the good-noise event does not use the mass, the conclusion is simultaneous throughout the mass interval. For $p>1$ and any common coupling of the original outgoing laws along a prescribed sequence indexed by the compatible $N$, the first Borel–Cantelli lemma gives the same bounds for all sufficiently large $N$ almost surely. The expectation of the untruncated inverse does not follow from this probability estimate.

**Other branch choices and fine-field integration.** For any fixed pair of cutoff choices with the [closed uniqueness margin](compact_october_predictor.md), the finite-box compactness argument works at any single positive tag with zero noise: it treats any sequence of tags and yields a uniform positive cell coefficient $c$ for the deterministic predictor row. If all actual internal noise chords are at most $\tau=\min(1/128,c/32)$, the operator norm of the row difference is at most $8\tau$. Indeed every path changes by at most $8\tau$ in the adjoint representation, and Cauchy–Schwarz bounds the normalized sum over 81 endpoints. Both row norms are at most one, so their Gram difference has norm at most $16\tau$. The local cell bound on the joint energy loses at most $16\tau\|y_C\|^2$, retaining $c/2$ times its joint norm. This supplies its fine anchor. The one-edge tail with this $\tau$ gives a cell-failure bound $N^{-\kappa\tau^2}$ eventually. One can choose $A^4\kappa\tau^2\ge p+4$ and then propagate the anchor exactly as above. The resulting cutoff-dependent positive gap is uniform in the fine input.

For an arbitrary viable choice without an identified margin, suppose also that $\beta/\log N$ tends to a finite positive limit, and retain the original fine-plaquette test of the [sampled good-cell proof][fine]. At every raw temporal assignment and spatial pins on finitely many fixed slices, the [conditional cap comparison](signed_mean_second_lift.md) makes at least half the cells in every sufficiently large fixed rectangle pass that fine test, except on a set of conditional absolute fine-sea probability at most $N^{-p}$ with arbitrarily prescribed $p$. On a fine cell passing its test, the original sampled near-flat comparison gives a joint cell floor $121997/4104000$ whenever the 216 noise chords pass its fixed outgoing tolerance. Conditional on the fine field and tag, noises of the fine-good cells in the box are independent. The same tail and union estimates, now with at least $A^4/2$ candidate cells per rectangle, put one joint-good cell in every rectangle with probability at least $1-N^{-p}$ after enlarging $A$ and the target exponent. Propagation gives a positive sampled gap outside an exceptional set of the same order in the conditional original bare absolute sea. At $m=-12/(25\beta)$ the [signed forest normalization](conditional_angular_forest.md) also controls that exceptional absolute mass in signed-vacuum units. This last comparison integrates the remaining fine spatial variables. Uniformity for every single fine field at arbitrary viable cutoffs remains open.

[kernel]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L47-L74
[noise]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/haar_minorization_review.md
[fine]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/logarithmic_joint_sign.md
