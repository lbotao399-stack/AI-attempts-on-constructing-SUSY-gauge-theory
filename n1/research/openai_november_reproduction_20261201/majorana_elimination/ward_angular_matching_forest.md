# A necessary mass coefficient of 41/50 on every admitted period

Wilson–Majorana B08/C14, [issue 107][issue] and [issue 149][angular-issue], input `f54e6619`. Human operator Li Botao. Calculation by OpenAI Codex. Use the original Wilson gauge weight, oriented Majorana Pfaffian and antiperiodic thermal seam. The November [mass calibration][qcd] requires a common running family. We sharpen the [four-direction angular coefficient][star] from $77/100$ to $41/50$ in the signed decay theorem. Write $N$ for the period, $\beta=4\log N/K$ for stiffness with fixed $K>0$, $g^2=4/\beta$ and $m$ for the bare mass in $[-1/2592,1/2592]$. On any sequence $3\mid N$, $N\to\infty$, for which the vacuum-normalized full Ward determinant $\delta$ satisfies $N^9|\delta|/g^4\ge a$ for a fixed $a>0$,
$$
                         \liminf_{N\to\infty}(-\beta m)\ \ge\ \frac{41}{50}.
\tag{1}
$$
The [signed two-history numerator and denominator][decay] at $m=-12/(25\beta)$ have total absolute magnitude in squared signed-vacuum units with upper logarithmic rate, in units $\beta/N$, at most $-17/75$. At $m=12/(25\beta)$ the corresponding upper rate is $-13/15$.

Keeping positive angular tilt on every bond through successive integrations raises (1) to [53/50](ward_angular_thinning.md).

## Forced Neumann rectangles

Use each open four-dimensional rectangle of the [high-site and tangent comparison][forest]. Its volume is $v$, and its sides are between $L$ and $2L$ for the prescribed $L$ of order $\sqrt\beta$. The local integer coordinates give each positive bond a direction $i=0,1,2,3$ and base parity $h=0,1$. Each pair $(i,h)$ is a matching. Integrate the first six matchings in the order
$$
 (0,0),\ (1,0),\ (2,1),\ (3,1),\ (2,0),\ (3,0).
$$
Use angular tilt $9/10$ on each, and $11/10$ on the remaining $(0,1),(1,1)$. For each low-mode witness choose a permutation of axes and a common parity shift. Uniformly averaging these choices gives every original internal edge mean tilt $19/20$. At least one choice bounds its weighted mismatch by $19/20$ times the unweighted total. Take the finite union outside the conditional expectation. Every matching has $v/2+O(v/L)$ edges before high-site restriction. The two remaining matchings form open paths. Following one in the increasing direction, the displacements alternate $+e_0,-e_1$, where $e_i$ is the unit lattice step on axis $i$. Each increases $x_0-x_1$ by one. Removing the high-set cut edges in the donor leaves $O(v/L+v/\sqrt\beta)$ runs, including isolated high sites. The forest angular integral costs $(1-e^{-4(11/10)\beta})/[4(11/10)\beta]$ per retained edge. Parity is local to the open rectangle, including when the global period is odd.

## Conditional radial cost

Fix a target $Q$ from $x$ to $y=x+e_i$ in the current matching. Discard its light test within three sites of a rectangle boundary as needed. Use the Haar-preserving two-star rotations and the radial marginal inequality of [the conditional calculation][star]. The target rotates by unit speed. The rotations on the arms at $x$ use positive speeds, and those at $y$ have the opposite sign. For each signed transverse direction $s$, let $a_s,b_s$ be the corresponding speed magnitudes at $x,y$. A missing angular factor has price zero. The collinear outer arm at each end and each first parallel helper are in the opposite parity of direction $i$. Let $f$ be its tilt if its matching is still present, zero if already removed. Upper bounds may retain a removed boundary test at its full price. Minimize the outer collinear cost by taking its speed at each end to be the sum of that end's six transverse speeds divided by $6+8f$.

In direction $s$ rotate the parallel links at $x+s$ and $x+2s$ on the left with respective speeds $c_1,c_2$. Transport the target generator through the transverse arm at $x$, then through the fixed transverse link from $x+s$ to $x+2s$. The first transported generator is constant along the arm's own rotation. Integrating from the outer link inward gives a triangular change of Haar variables. Cyclicity of the real quaternion trace combines the target square into a rotation of speed $1-a_s-b_s-c_1$. For the square between the two parallel helpers it combines the two rotations into speed $c_1-c_2$. Four remaining faces of the first helper and five of the second contain no other moving bond. The second helper is a different edge of the target matching. Charge its full tilt $9/10$ in every ordering within that matching. Its contribution and the two squares therefore cost at most
$$
 (1-a_s-b_s-c_1)^2+(4+8f)c_1^2+(c_1-c_2)^2+(5+8\cdot9/10)c_2^2 .
$$
In the four-times-curvature units of the donor, put $q=(5+8\cdot9/10)/(6+8\cdot9/10)$. Minimizing first over $c_2$ and then over $c_1$ gives
$$
              \frac{4+q+8f}{5+q+8f}(1-a_s-b_s)^2 .
$$
Every other changing square is a pair of noncollinear arms at one end, at cost the squared speed difference. Each later test on such an arm costs eight times its own tilt times the squared speed. The finite forced fermion factor is frozen by the donor's bounded one-link logarithmic derivative, since this stencil has fixed size and bounded speeds.

In the table the six speeds at $x$ are in thousandths, in increasing transverse axis order and negative, positive sign order within each axis. The speeds at $y$ reverse each sign pair. $C_j$ denotes the complete cost at integration step $j$.

| $(i,h)$ | $1000(a_s)$ | $C_j$ |
|---|---|---|
| $(0,0)$ | $86,97,96,96,96,96$ | $4080726625357/898915000000$ |
| $(1,0)$ | $81,225,107,107,107,107$ | $94972602171/22472875000$ |
| $(2,1)$ | $252,91,252,91,120,120$ | $342394602461/89326875000$ |
| $(3,1)$ | $290,105,290,105,117,286$ | $2387082665929/714615000000$ |
| $(2,0)$ | $112,309,112,309,306,125$ | $16842779137/5865000000$ |
| $(3,0)$ | $131,362,131,362,313,313$ | $1691608901/733125000$ |

## Tangent determinant and the signed estimate

Use integer edge weights nine and eleven for the flat returns. Every full-lattice site has degree $76$ in these weights. Let $R_{2j}$ be the weight of closed walks of length $2j$ from one such site. Symmetry of the adjacency matrix gives this return as the sum of squares of its $j$-step entries. Inversion followed by one unit translation exchanges the two site parities and preserves the matching weights. The [tangent determinant proof][forest] applies to this periodic adjacency with the same degree bound. For each of the finitely many walks through order 24, the missing edges near the boundary and high-set complement have the same vanishing density as in that proof. Each translated path of fixed parity carries its prescribed bounded weight, so the original finite-walk comparison on the curved links still applies.

After the heavy-path integral, the flat entropy cost is bounded by $\log(76/11)$ minus the truncated return sum. Each light matching contributes its logarithmic gain on half the sites. The strict lower margin for the bad-rectangle exponent at $u=41/50$ is
$$
 \frac12\log\left[\left(\frac{11}{76}\right)^2
    \prod_{j=1}^{6}\left(1+\frac{8(9/10)}{C_j}\right)\right]
 +\sum_{\substack{1\le j\le12\\\mathrm{return\ orders}}}
        \frac{R_{2j}}{2j\,76^{2j}}
 -2\frac{19}{20}\frac{41}{50}
 >\frac{16}{100000}.
\tag{2}
$$
[Exact replay](check_ward_matching_forest.py) enumerates the moving faces and both parity return sums and uses 80 positive terms of the logarithm series. Fix the profile, tangent and price tolerances inside this margin. This proves the donor's exponential bad-rectangle bound at $u=41/50$, with a strict neighborhood in $u$. Its [positive auxiliary comparison and signed cofactor restoration][decay] apply with every fixed $0\le b<41/50$ throughout $m\ge-b/\beta$ in the cap.

In particular at any subsequence with $-\beta m\le b<41/50$, take a further subsequence with $m$ convergent and $b\ge0$. The one-row estimate of the signed theorem gives an upper rate at most $-(41/50-b)/3$ for $m\to0$. For a positive limiting mass the factor $(1+m)^{-N/3}$ already pays every polynomial. Multiplying the two independent row bounds controls the determinant. Either case contradicts the floor in (1). Substituting $\beta m=\mp12/25$ yields the two rates stated above. The negative endpoint sign and the existence of a common critical trajectory remain open.

Independent internal OpenAI Codex reviewer `transfer_review` enumerated the 27 moving links and 102 affected faces, reproduced the six curvature costs and the return margin, and checked (1) against the signed cofactor theorem. Internal OpenAI Codex reviewer `scope_review` independently checked the curved-link rotation identities and the two endpoint rates.

[angular-issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[star]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/angular_axis_forest.md
[decay]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
