# Independent review of adjoint temporal-link conditioning

Issue 149, Wilson–Majorana B08. Human operator Li Botao. Independent AI review by OpenAI Codex on `b591a887ac5741c673c4fed0bc8a63ef9850f7c1`. I checked the [adjoint observation](observed_adjoint_temporal_links.md) against the October submission at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The original block density and nested gauge identity matched the submitted blobs `b5b53828c5fb3fe94e1a69a4b0a24625371290ad` and `33365810cb4e12dac569e2e3b8d5436268614c0f`. [Block.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L44-L73) · [History.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L120-L134)

**Haar disintegration.** After the spatial last links are integrated, independent central noises along a cycle of length $n$ give the product density $K_z^{*n}(TP^{-1})$ at fixed prediction $P$, where $T$ is the actual fundamental cycle product and $z$ is the last stiffness. This formula for the product density gives the density of the prescribed raw assignments inside the integrated invariant mark by the rooted forest identity. At fixed predictions the density of every individual raw link still depends on that prediction. Among the $2^n$ fundamental lifts of $n$ adjoint links, $2^{n-1}$ have each product sign, with equal weights in the reference Haar disintegration. The marked law is obtained by weighting those lifts by their densities. This argument uses disjoint cycle edges and retains all shared predictor tags. [Original raw-path reduction](observed_temporal_holonomies.md)

Independent root gauges are available because the roots are distinct embedded sites. Average $T\mapsto aTa^{-1}$ in the full marked integral. For the unitary irreducible representation of dimension $j$, Schur orthogonality sends $j\chi_j(TP^{-1})$ to $\chi_j(T)\overline{\chi_j(P)}$. Averaging the fundamental lift sign multiplies this by $(1+(-1)^{j-1})/2$. This proves (1) for every raw adjoint assignment by continuity. Independent root averages require a gauge-invariant mark.

**Both central bridges.** For $c=I$ or $-I$ condition the $n$ ordered increments of density $K_z$ on product $c$. Choose $X^2=-I$ and a lift of the desired conjugacy class $e^{\vartheta X}$ with $0\le\vartheta\le\pi/2$. The change
$$
 g_j\longmapsto e^{-(j-1)\vartheta X/n}g_j e^{j\vartheta X/n}
$$
sends the product to $ce^{\vartheta X}$. It preserves the Haar fiber measure on the first $n-1$ free increments. Both conditioned bridge laws are invariant under simultaneous conjugation because $c$ is central. Conjugating by a group element that sends $X$ to $-X$ gives $\mathbb E_c\operatorname{tr}(Xg_j)=0$. With the original half fundamental trace and $\operatorname{tr}(g_j)/2\le1$, Jensen gives
$$
 K_z^{*n}(ce^{\vartheta X})\ge
 K_z^{*n}(c)\exp[-nz(1-\cos(\vartheta/n))].
$$
Adding at the two centers compares the averaged kernel to its identity maximum. The $n^3$ cycles therefore give (2), including $n=1$.

**Trace-zero replay.** At adjoint trace zero the two fundamental traces are $x=1,-1$. Starting with $\chi_0=0$, $\chi_1=1$, evaluate $\chi_{j+1}=x\chi_j-\chi_{j-1}$ at both traces. The exact lift average at every positive dimension is
$$
 \frac{\chi_j(1)+\chi_j(-1)}2=
 \begin{cases}
 1&j=1\pmod 6,\\
 -1&j=5\pmod 6,\\
 0&\text{otherwise},
 \end{cases}
$$
where the arguments in this formula denote the fundamental traces. I replayed the recurrence for $1\le j\le720$ and exhaustively counted both product-sign fibers for $1\le n\le12$. Thus the first available nonconstant dimension is five, with coefficient $-\overline{\chi_5(P)}(I_5/I_1)^n$. Particular predictions may also cancel this coefficient.

**Bessel and signed bounds.** For order $k\ge1$, integrating by parts in the positive tilted integral on $[-1,1]$ bounds $I_{k+1}/I_k$ by $\exp[-\operatorname{arsinh}((2k+1)/(2z))]$. Summing over $1\le k<d$ gives $\beta A_d(C\beta)\to(d^2-1)/(2C)$. The remaining terms are bounded by a polynomial times a geometric series with ratio $\exp[-n\operatorname{arsinh}((2d+1)/(2C\beta))]$. For $n\ge\gamma N$ this ratio tends to zero, uniformly. At $z=0$ the density is exactly one. The two-history product thus has supremum error $\delta$ from one of upper logarithmic rate $-\gamma(d^2-1)/(2C)$ at speed $N/\beta$, with $d=3$ or $5$. [Pinned consecutive-order bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b591a887ac5741c673c4fed0bc8a63ef9850f7c1/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/terminal_cycle_sources.md)

These two mixing exponents are attained by the one-cycle likelihood at prediction $P=I$, before fine-field integration. Under the weight $e^{zt}(1-t^2)^{k-1/2}$ the mean of $t$ is $I_{k+1}/I_k$. Substituting $v=z(1-t)$ and applying dominated convergence to the two positive integrals gives
$$
 \lim_{z\to\infty}z(1-I_{k+1}/I_k)
 =\frac{\int_0^\infty v^{k+1/2}e^{-v}\,dv}{\int_0^\infty v^{k-1/2}e^{-v}\,dv}
 =k+\tfrac12 .
$$
Consequently $z\log(I_d/I_1)\to-(d^2-1)/2$. At $z=C\beta$, $n/N\to\gamma$, the leading coefficient for prescribed identity is $9(I_3/I_1)^n$ and for prescribed trace zero it is $-5(I_5/I_1)^n$. The next surviving dimension has a strictly smaller upper rate. This gives equality in the respective one-cycle error exponents; integrating the marked law can change them.

Let $Z$ be the signed unrestricted vacuum, $Z_{\rm abs}$ its absolute integral, $F$ the undivided two-history fitting mark, and $M=\int|F|$. For $\xi=\delta(Z_{\rm abs}/Z)^2<1$, subtraction of the observed and unobserved fractions yields
$$
 |B_{\rm adj}-B|\le
 \frac{\delta M/Z^2+\xi|B|}{1-\xi},\qquad |B|\le M/Z^2 .
$$
The signed comparison gives $Z>0$ and $Z_{\rm abs}/Z\to1$; applied separately to a single cycle graph, the likelihood estimate also gives positivity of each observed vacuum. The pinned separated-cofactor theorem bounds each absolute undivided Ward row in signed units by upper rate $-(b_{\rm pole}-b)/3$ at $t=N/3$ on even mesobox refinements, $-b/\beta\le m\le0$, $0\le b<b_{\rm pole}$. Independent histories double that exponent for $M/Z^2$. These facts prove (3) with the indicated mass range, including $m=-12/(25\beta)$. [Separated cofactor](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md) · [Signed normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md)

**Both original running endpoints on all compatible periods.** The all-period angular theorem controls the integral of the absolute undivided row before summing the independent histories. Its reweighted coefficient is $u=77/100$. At $m=\pm12/(25\beta)$ its one-row upper rate is $-(u\pm12/25)/3$, with the sign of $m$. The normalized vacuum satisfies $Z_{\rm abs}/Z\to1$ on this angular strip as well. Keeping $3\mid N$, viable depths, $n\ge\gamma N$ and $z\le C\beta$ as before, the two-history difference has the following upper rates:

| Running mass | Arbitrary adjoint links | All cycle products of trace zero |
|---|---:|---:|
| $-12/(25\beta)$ | $-29/150-4\gamma/C$ | $-29/150-12\gamma/C$ |
| $+12/(25\beta)$ | $-5/6-4\gamma/C$ | $-5/6-12\gamma/C$ |

The $b_{\rm pole}$ estimate at negative mass uses its mesobox refinements. A physical sign at $N/3$ still requires a lower margin for the unrestricted fitted observable. [Absolute undivided rows](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md) · [All-period coefficient and signed restoration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md)
