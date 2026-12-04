# Exact limiting sampling pressure at fixed negative mass

Fix the actual lower Ward mass $m=-a=-1/2592$, bare stiffness $\beta=4\log N$, and the [positive retained partition $Z_\eta$][pressure] for $0<\eta\le1$. For a flat momentum $p$ write $D_{-a}(p)$ for the original Wilson spin symbol, with real scalar part $W(p)-a$, $W(p)$ the sum of $1-\cos p_\mu$ over its four axes, and skew part $i\sum_{\substack{\mu=0,\ldots,3\\\mathrm{lattice\ axes}}}\gamma^\mu\sin(p_\mu)$ in the Euclidean lattice frame. Its singular values are at least $a$. Put $L=50$, the side of the limiting Neumann cell, and let $k\in[-\pi,\pi]^4$ be its coarse momentum. The compression of the flat inverse to normalized cell constants has spin symbol
$$
 B(k)=
 \sum_{\substack{n\in\{0,\ldots,L-1\}^4\\ \mathrm{momentum\ aliases}}}
 \left[\prod_{\substack{\mu=0,\ldots,3\\\mathrm{axes}}}
 \left|\frac1L\sum_{\substack{j=0,\ldots,L-1\\\mathrm{sites\ on\ cell\ axis}}}
        e^{ijp_\mu}\right|^2\right]D_{-a}(p)^{-1},
 \qquad p=(k+2\pi n)/L .
$$
The quantity $\log_+ u$ means $\max(0,\log u)$. For the actual compact gauge integrals,
$$
 \lim_{\substack{N\to\infty,\ 3\mid N\\\mathrm{thermal\ tori}}}
 V^{-1}\log(Z_\eta/Z_m)
 =
 \frac6{50^4}\int_{[-\pi,\pi]^4}
 \log_+\!\big(\eta\,\|I+2aB(k)\|\big)\,\frac{d^4 k}{(2\pi)^4}.       \tag{1}
$$
Thus the pressure vanishes exactly for $\eta\le\eta_*$, where $\eta_*^{-1}=\max_k\|I+2aB(k)\|$. We obtain the strict bracket
$$
 \frac{5183}{5185}<\eta_*<\frac{999627885720}{10^{12}}.              \tag{2}
$$

**Reduction of the interacting pressure.** Use the positive physical singular-pair clip $H_a(D)$ and its [signed pressure comparison][physical]. Write $G$ for $\log[p_M H_\eta(R)/H_a(D)]$. All quantities are defined even when the original matrix is singular. In the framed-link comparison for the [Wilson pressure, eq. (1)][frame], the sum of trace norms of individual changed hopping bonds is bounded by $CV(l^{-1}+l\sqrt{E/V})$ for $1\le l\le N/4$. Indeed the proof bounds the internal bonds by a sum of plaquette chords in the ordered tree frame and charges the remaining bonds by their count; it chooses one translated frame with this total cost. The restricted Neumann bonds are a subset of the same links. This bounds the trace-norm difference to the flat Neumann operator in that same frame, independently of how the two box partitions intersect.

For the smooth function defining $S$, Duhamel's formula along unitary exponentials bounds the trace-norm difference by $C_a\|W_{\rm box}-W^0_{\rm box}\|_1$ using the finite first absolute Fourier moment. Here superscript zero denotes flat links in the comparison frame. The products defining $S^2$ preserve the estimate, and the resolvent identity gives $\|M^{-1}-(M^0)^{-1}\|_1\le a^{-2}\|M-M^0\|_1$. Apply the resulting trace-norm bounds to $R$. The scalar functions $\log$ on fast singular values, $\log\max(a,\cdot)$ on physical ones, and $\log\max(\eta,\cdot)$ on residual ones are Lipschitz on the required ranges. The ordered singular-value trace inequality thus gives
$$
 |G(U)-G(I)|/V\le C_{a,\eta}(l^{-1}+l\sqrt{E/V}).
$$
The two positive laws in this comparison have mean energy at most $CV/\beta$: their unnormalized fermion weights are bounded by $10^{6V}$ and their partitions are at least $Z_m$. Apply the half-stiffness and signed floor bounds from [the pressure proof][pressure], then Jensen. With $l=\lfloor\beta^{1/4}\rfloor$ both mean errors tend to zero. Jensen bounds the log ratio of their partitions between the two means of $G$ (apply the inequality to $e^G$ and $e^{-G}$). The per-site log ratio of the physical $H_a(D)$ partition to $Z_m$ tends to zero. Therefore the left side of (1) is the limit of $G(I)/V$.

**Flat thermal tori.** Remove one interior coordinate layer from each length-51 interval on each axis. This deletes at most $196N^3$ sites. The shortened axes give a torus of side $50\lfloor N/50\rfloor$ with all cells of side 50. Extend its flat Wilson matrix by identity on the deleted sites, its lift by zero, and transport the temporal spin seam. The Wilson stencils differ only at the deleted layers and their neighbors; the two lifts differ only on cells meeting those layers. Their ranks of difference are at most $C_a N^3$ and their norms are bounded. The same trace-norm argument changes $G(I)$ by at most $C_{a,\eta} N^3$. Both padded and original fast matrices have gap $a$. The padded unit entries contribute zero to $G$.

On a flat cell only its three color-constant directions per spin have nonzero lift, by the [Neumann gap][endpoint]. Thus $S=\sqrt{2a}$ times the orthogonal projection onto cell constants. The physical clip is the actual absolute Pfaffian at flat links. On the constant subspace $R^{-1}$ has symbol $I+2a B(k)$, by the resolvent formula. The orthogonal complement contributes only singular value one. The alias weights are the squared discrete Fourier overlaps of a normalized cell constant and sum to one. Each spin matrix $I+2a B(k)$ is a real scalar plus $i$ times a real Euclidean Clifford vector; all four singular values agree, and there are three colors. Counting once per Majorana pair leaves the factor six. The thermal coarse grid, offset by half a mesh in time, gives the stated Riemann integral. Continuity of the norm gives the threshold claim, since a strict excess at any $k$ persists on an open set.

**A lower bound for the threshold.** For $y_\mu=1-\cos p_\mu$ and the singular value $\sigma_{-a}(p)$, the exact Wilson identity gives
$$
 2\sigma_{-a}(p)^2-(2-a)^2 W(p)
   =4\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}y_\mu y_\nu
     +a^2(2-W(p))\ge0.
$$
For $W(p)>2$ use $2\sum_{\mu<\nu\;\mathrm{axis\ pairs}}y_\mu y_\nu\ge W(p)(W(p)-2)$, from $0\le y_\mu\le2$. Equality in the displayed formula occurs precisely at a momentum with a single axis equal to $\pi$ modulo $2\pi$ and all others zero. Since $\|I+2aD_{-a}(p)^{-1}\|^2=1+4aW(p)/\sigma_{-a}(p)^2$, its norm is bounded by $(2+a)/(2-a)$. A convex average of these matrices can reach that upper bound only if a contributing alias is a maximizing momentum. As $L$ is even, that requires coarse $k=0$, where the only nonzero weight selects the zero fine momentum and the norm equals one. Compactness now makes the inequality for the maximum strict. The independent Codex reviewer derived this strictness argument, an explicit margin and the exact maximum on a one-axis line. [Separate derivation](smooth_box_bloch_review.md)

**Explicit upper bound.** Take $d=1,2,3,4$ of the coarse momentum coordinates equal to $\pi$ and the others zero. Imaginary terms cancel between paired aliases. In a nonzero coordinate the positive representatives are $p=(2j+1)\pi/50$, $0\le j<25$, each with paired weight $4/[50^2(1-\cos p)]$. Use the product of those weights and the positive real entry $(W(p)-a)/\sigma_{-a}(p)^2$ in $B(k)$. Exact rational enclosures for $10^{12}/\|I+2aB(k)\|$ follow.

| Number of coordinates equal to $\pi$ | Lower bound | Upper bound |
|---:|---:|---:|
| 1 | 999676254858 | 999676254859 |
| 2 | 999641257228 | 999641257229 |
| 3 | 999631410009 | 999631410010 |
| 4 | 999627885719 | 999627885720 |

The [verifier][check] encloses $\pi$ by the alternating Machin series, encloses the cosines by rational Taylor polynomials, and sums the finite positive intervals with their permutation multiplicities. In one active direction the normalized block-constant matrix element of the $j$th power of the antiperiodic shift is $1-2j/50$ for $0\le j<50$. Thus the same $B$ equals the sum of $(1-2j/50)(1-a)^{49-j}$ over these powers divided by $1+(1-a)^{50}$. This independently checks the weight and the spin normalization.

**What this determines for the sign test.** Equation (1) determines the vacuum reweighting cost per site. The corrected weight depends only on adjoint links apart from the common fundamental Wilson action. Holding both adjoint histories fixed therefore leaves the original center-sign variation of the complete physical probe in force. Under the 24 probe changes in one history its unweighted mean is $-1/6$ times the starting real kernel. Starting with the positive original uniform-flux example, at least one such change gives a negative value at most $-1/6$ of the starting value, with identical $D,M,R$ and corrected fermion weight in both histories. This holds at $N=36$ as well, using the short-period option for $S$. The unintegrated signed source and its adjoint spectral data consequently leave an actual fundamental gauge average to be evaluated. [Uniform flux][flux] · [Center transformations][center]

[pressure]: smooth_box_pressure.md
[endpoint]: smooth_box_endpoint.md
[check]: verify_smooth_box_bloch.py
[physical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_clipping_pressure.md
[frame]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pfaffian_pressure.md#L8-L16
[flux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/ward_matched_flux_orbits.md
[center]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_probe_ward_center_signs.md
