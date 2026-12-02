# Arbitrary slab joins, independent fields and thermodynamic Majorana pressures

Wilson–Majorana B08/C14, [Issue 107][issue], input [4815a4bb][input]. The November [massive-QCD source norm and chiral common-limit test][source] require the partition used in each normalized reading. Let $V=N^4$ be the site count and $0<g\le1$ the singular-value clip in the [box sampler][box]. Keep $M=9$ for the original Wilson matrix and $M=10$ for the regular curvature-tilted matrix. One independent field from either positive reference at stiffness $\beta$ costs at most
$$
 C V\exp\{CN^3[\log(2+\beta)+\log(M/g)]\}                              \tag{1}
$$
in expected node evaluations and Haar draws. This holds for every admitted period, with the original thermal seam. At $\beta=4\log N$ and fixed $g$ the old bound had $\log N$ in the surface exponent; (1) has $\log(2+4\log N)$. The model uses exact arithmetic and compact-group draws.

For each fixed choice of mass, stiffness and clip the log partition per site has a thermodynamic limit, denoted here by its limit expression. For the original periodic gauge and antiperiodic time geometry,
$$
 \left|N^{-4}\log Z_N-\lim_{k\to\infty} k^{-4}\log Z_k\right|
 \le \frac{C}{N}[\log(2+\beta)+\log(M/g)].                               \tag{2}
$$
The same estimate holds for free boundaries. For positive bare mass $0<m\le1/2592$, take $g=m$ for the physical operator. Since $\operatorname{Re}D_m\ge mI$, every singular value is at least $m$ also in a free box. The Pfaffian has positive orientation by continuation from large mass. Thus (2) applies to the original signed Wilson–Majorana partition at every such mass, including the upper endpoint. At the negative endpoint it applies directly to the two positive reference laws.

## Equal open cuts determine all open lengths

Fix a transverse section of $A$ sites with its specified free or periodic boundaries. Write $f(n)$ for the log partition of an open slab of length $n$ in the remaining direction. Assign every forward link to its tail. At a joining plane restore all cut Wilson hops and missing complete curvature stencils. The change in the matrix rank is at most $CA$ also for a wrapped join. Integrating the singular-value counting difference against $dx/(2x)$ on $[g,M]$ gives log weight error at most $CA\log(M/g)$. Every cross plaquette costs nonnegative Wilson action. Hence for all positive lengths $l,r$,
$$
 f(l+r)\le f(l)+f(r)+CA\log(M/g).                                         \tag{3}
$$

Two equal independent children have identical exposed tangential-face laws after reflection in the splitting axis. Reflecting the sites and conjugating spin by $\gamma_5\gamma_\mu$ for the normal axis $\mu$ implements reflection of $D_m$; $H=\gamma_5D_m$ changes sign under that conjugation. The scalar curvature mask $P$ uses all faces at the prescribed distance from each site. Thus reflection carries $G=H+iP$ to a unitary conjugate of $-G^\dagger$, with identical singular values. Keep masks with complete stencils inside each core. A change in this convention on a normal cut costs at most $CA$ in rank. On an open temporal interval a site sign moves any antiperiodic seam outside the interval.

Partition each tangential $SU(2)$ link into cells of quaternion chord diameter at most $(1+\beta)^{-1/2}$. Comparing volumes of disjoint balls on the three-sphere gives at most $C(1+\beta)^{3/2}$ cells per link. Cauchy–Schwarz gives probability at least the reciprocal of the number of product cells that two independent draws from the same face law match. In addition restrict the unused Haar normal links to identity balls of this radius, costing at most $CA\log(2+\beta)$ in negative log probability. Every cross plaquette then has chord at most $C(1+\beta)^{-1/2}$. The scalar quaternion identity $1-\operatorname{tr}U/2=|U-I|^2/2$ gives total cross action at most $CA$. With the rank bound this proves
$$
 f(2n)\ge 2f(n)-CA[\log(2+\beta)+\log(M/g)].                             \tag{4}
$$

Adding the error constant in (3) makes $f$ subadditive. Its linear lower bound follows by restricting all $O(nA)$ links to the same identity balls and bounding the fermion factor below by $g^{6nA}$. Fekete's lemma gives the finite limit $\lim_{j\to\infty}f(j)/j$. Its infimum formula and the iteration of (4) give respectively
$$
 n\lim_{j\to\infty}f(j)/j-CA\log(M/g)
 \le f(n)\le n\lim_{j\to\infty}f(j)/j+CA[\log(2+\beta)+\log(M/g)] .
$$
For the upper bound divide (4) on lengths $2^j n$ by $2^{j+1}$ and sum the geometric errors. Subtract the three pressure expressions at $l+r,l,r$. The absolute cost of every open join is bounded by $CA[\log(2+\beta)+\log(M/g)]$, uniformly even for unequal lengths.

## Closing a periodic direction

At even length $2l$, match both exposed faces of the two reflected $l$-slabs in a single joint cell, with the second slab in the matching order. The two wraps use independent normal links. This bounds the log ratio of the cyclic partition to the squared $l$-slab partition on both sides by the same surface error, and hence also the cost of closing an open slab.

At odd length $2l+1$, first put $gI$ on the central slice's fermion fibers. Delete its adjacent matter hops and the matter hop across the outer wrap; use each of the two surviving cores' own complete mask. Both the open and the cyclic matrix change by rank at most $CA$. The two auxiliary matter factors now coincide: both contain the same central dummy factor and one factor for each of the two reflected open cores. Every original gauge plaquette remains in the corresponding geometry.

In the auxiliary **open** measure condition on the central tangential gauge field. The gauge action splits into two halves, with a single common central-slice action. Normal links between the central slice and the two cores are distinct. Integrating them in their own halves leaves independent reflected cores with identical conditional far-face laws. The outer normal links needed to close the slab are still independent Haar. For every central field the same cell-matching estimate bounds the mean closure probability from below by $\exp[-CA\log(2+\beta)]$; its upper bound is one. Restoring the two original fermion weights proves the claimed closure estimate at odd length. This avoids any overlap assumption on face laws of slabs of different lengths.

Every split of a cyclic parent therefore has the open joining cost plus its one closure cost. In the [exact rejection sampler][box] the fermion envelope costs a further $CA\log(M/g)$. Along a longest-side descent the sum of cross-sectional areas is at most $CN^3$. Expanding the sum of child costs times inverse mean acceptance gives (1). Closing an axis uses this argument only at the actual periods $N\ge36$.

## Pressure at the physical upper mass and separation of the lower references

Tile any open cube of side a multiple of $N$ with open $N$-cubes, using rectangular joins one axis at a time. The total interface area divided by the large cube volume is at most $4/N$. Two arbitrary side lengths have a common multiple. Their free pressure densities therefore form a Cauchy sequence with the error in (2). Closing each of the four axes costs an additional $CN^3[\log(2+\beta)+\log(M/g)]$ in the cubic log partition. This proves (2) for the specified thermal law. The infinite-volume comparison uses the same parameters on the two sides even when the finite cube is evaluated at running stiffness.

At $d=d_0=1/2592$, let $L$ be the fixed face count in the original curvature mask. With $p_*(\beta)$ and $p_{H_g}(\beta)$ denoting the thermodynamic log partitions per site of the regular and hard-clipped references, the [finite endpoint bounds (3)][tilt] now give, for all sufficiently large real $\beta$,
$$
 c_d\exp[-3d_0^2\beta/(4\cdot10^6 L)]
 \le p_*(\beta)-p_{H_g}(\beta)\le C_d/\beta^2 .                           \tag{5}
$$
Indeed apply (2) on $N=3\lceil e^{\beta/4}/3\rceil$ at $\beta_N=4\log N$. The combined finite-size error is at most $C_d\log(2+\beta_N)/N$. The coefficient $3d_0^2/(4\cdot10^6L)$ is strictly less than $1/4$. Since the energy per site lies in $[0,12]$, each log pressure is 12-Lipschitz in $\beta$ at fixed mass and mask. The change from $\beta_N$ to $\beta$ costs at most $C e^{-\beta/4}$. Both errors are absorbed by decreasing the lower constant and increasing the upper constant. At this mass the unrestricted signed Ward numerator still needs a sign estimate.

[Finite matching, odd closure and tiling checks](check_clipped_transfer_cost.py). OpenAI Codex reviewer `transfer_review` checked the subadditivity, doubling, odd closure and pressure limit, and supplied the strict infinite-volume separation (5).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4815a4bbfa5fa6b26557868588a5252b7536d3f7
[box]: clipped_gauge_sampling.md
[source]: regular_reference_ward_moments.md
[tilt]: tilted_clipped_endpoint.md
