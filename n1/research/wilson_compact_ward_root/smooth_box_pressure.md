# Pressure of the retained Majorana sampling weight at the physical Ward endpoint

Fix $a=1/2592$, bare mass $m=-a$, $V=N^4$ and $\beta=4\log N$. Use the [positive fast matrix $M$, lift $S$ and contraction $R$][split] on the balanced boxes of the [endpoint calculation][endpoint]. The positive fast partition $Z_M$ and the original signed thermal partition $Z_m$ obey, for some $C_a,c_a>0$ and all sufficiently large required periods,
$$
 e^{-C_aV}\le Z_m/Z_M\le e^{-c_aV}.                                      \tag{1}
$$
For a charge-compatible matrix $R$, write $H_\eta(R)$ for the product over its singular pairs of $\max(\sigma,\eta)$, counting each pair once. For the positive partition $Z_\eta$ with gauge weight $p_M H_\eta(R)e^{-\beta E}$ we obtain instead
$$
 0\le V^{-1}\log(Z_\eta/Z_m)\le C_{a,\eta}(\beta^{-1/5}+N^{-1}),
 \qquad 0<\eta<(2-a)/(2+a) .                                    \tag{2}
$$
At the upper endpoint the left-hand side still tends to zero. In particular one may take $\eta=2591/2592$. The original matrix and every signed Ward row are kept in the numerator of the observable under this positive weight.

## The uncorrected pressure

The form inequality $2(W-a)+S^2\ge W$ follows from $W\ge W_{\rm box}$ and $x-2a+2af(x/a)^2\ge0$. If $E\le\epsilon_a V$ for a sufficiently small fixed $\epsilon_a>0$, the box count in the [endpoint proof][endpoint] supplies a subspace of dimension $r\ge c_a'V$ on which $S^2=2aI$. Let $P$ be the projection onto its image under $M^{-1}$. Since $\|M\|\le10$, the squared singular values of $M^{-1}$ restricted to the subspace are at least $1/100$. Thus
$$
 \operatorname{Tr}(I-R^\dagger R)
 \ge\operatorname{Tr}\big(W M^{-1} S^2 (M^{-1})^\dagger\big)
 \ge(2a/100)\operatorname{Tr}(WP).
$$
The periodic free heat-kernel majorant gives $\#\{\lambda(W)\le u\}\le C(1+Vu^2)$ for $0<u\le1$. In the heat trace at time $1/u$, take absolute values of all covariant walks, retaining the twelve fiber components. The free trace is bounded by $12[1+C N\sqrt u]^4$, from $1-\cos p\ge 2p^2/\pi^2$ on the centered interval. Markov's spectral bound costs a factor $e$. Choose a fixed $u>0$ so that for sufficiently large $N$ the count is at most $r/2$. Hence $\operatorname{Tr}(WP)\ge ur/2$. The contraction identity yields
$$
 |p_R|=\det(R^\dagger R)^{1/4}
 \le\exp[-\operatorname{Tr}(I-R^\dagger R)/4]\le e^{-c_a''V}.
$$
This includes a zero determinant. Under the positive $M$ law the complementary probability is at most $\exp[-\beta\epsilon_a V/2+CV]$. Indeed $p_M\le10^{6V}$ from the norm bound, $Z_M\ge Z_m\ge(1-a)^{6V}Z_{\rm g}(\beta)$ from the signed thermal floor, and the pure-gauge partition $Z_{\rm g}$ has $Z_{\rm g}(\beta/2)/Z_{\rm g}(\beta)\le e^{CV}$. These same upper and lower partition bounds give the lower inequality of (1). For its upper inequality integrate $|p_R|$ on both events and use $Z_m/Z_M=\mathbb E_M p_R>0$. [Signed floor and gauge comparison][pressure]

## Two comparisons valid on every field

The following inequalities compare the residual clip directly with a clip of the original Wilson operator $D$:
$$
 H_{a\eta/(2+\eta)}(D)\le p_M H_\eta(R)
                 \le H_{2a\eta/(1-\eta)}(D),\qquad 0<\eta<1 .          \tag{3}
$$
For invertible $D$, elimination in the two orders gives
$$
 R^{-1}=I+S D^{-1}S,\qquad
 D^{-1}=M^{-1}+M^{-1}S R^{-1}S M^{-1}.
$$
For each ordered pair of inverse singular magnitudes $x$ of $D^{-1}$ and $y$ of $R^{-1}$, min–max and $\|S\|^2\le2a$, $\|M^{-1}\|\le1/a$ imply $y\le1+2ax$ and $ax\le1+2y$. These imply
$$
 \max(1,a\eta x/(2+\eta))\le\max(1,\eta y)
                \le \max(1,2a\eta x/(1-\eta)).
$$
Multiply over paired values and use $|p_D|=p_M |p_R|$. At a singular field, add a positive scalar to $D$ and $M$ with $S$ fixed, avoiding the finitely many roots of the shifted determinant. Then take the scalar to zero by continuity. At $\eta=1/3$ the endpoints in (3) are $a/7$ and $a$. The [physical clipped-pressure bound][clip] gives (2) here because the flat singular symbol has minimum $a$. The lower bound follows from $H_{a/7}(D)\ge |p_D|$. Monotonicity covers smaller $\eta$.

## Raising the clip almost to one

For an auxiliary vector $y$ set $x=M^{-1}Sy$. The equations $Dx=SRy$, $y=Ry+Sx$ give
$$
 \|y\|^2=\|Ry\|^2+\langle x,(D+D^\dagger+S^2)x\rangle
                \le\|Ry\|^2+2\langle x,Wx\rangle .
$$
Fix $0<\varepsilon<1/4$ and put $c=2(1-a)-\varepsilon$. The [original Wilson square and curvature bound][edge] gives $a^2\|x\|^2+c\langle x,Wx\rangle\le\|Dx\|^2$ on a subspace of codimension at most $C_\varepsilon(1+E)$. Its preimage under $M^{-1}S$ has at most this codimension. For $y\ne0$ there, put $z=\|Ry\|/\|y\|\le1$. Since $Sx=y-Ry$, $\sqrt{2a}\,\|x\|\ge(1-z)\|y\|$. Combining with $\|Dx\|^2\le2a\|Ry\|^2$ gives the reviewer's sharper bound
$$
 c(1-z^2)\le4az^2-a(1-z)^2,\qquad
 (z+1)[(c+3a)z-(c+a)]\ge0 .
$$
Thus $z\ge(c+a)/(c+3a)$. For each fixed $1/3<\eta<(2-a)/(2+a)$, choose $\varepsilon$ sufficiently small. At most $C_\eta(1+E)$ residual singular values can be below $\eta$. Each costs at most $3\eta$ in raising the clip, so (3) implies
$$
 p_M H_\eta(R)\le e^{C_\eta(1+E)}H_a(D).
$$
Under the positive $H_a(D)$ law the expectation of $e^{\beta E/2}$ is bounded by $e^{CV}$ by the same half-stiffness comparison, using $H_a(D)\le 10^{6V}$ and its partition at least $Z_m$. Hölder gives $\mathbb E_{H_a(D)} e^{C_\eta E}\le e^{2CC_\eta V/\beta}$ for all sufficiently large $N$. Combine with [the physical pressure][clip] to obtain (2). For any larger clip the per-site increase of log partition is at most six times the logarithm of the ratio of thresholds. Approaching the stated limiting threshold from below proves the endpoint assertion.

At $\eta=2591/2592$ the strict inequality on $\eta$ follows from $2592\cdot5183-2591\cdot5185=1$. Equation (3) bounds the absolute value of each undivided $2j$-row coefficient divided by the corrected weight $p_M H_\eta(R)$ by $(4/a)^j$ for unit orthonormal rows, since $\eta/(2+\eta)>1/4$. Gauge-dependent rows and the original clover sums have the same norm factors as before. In particular the determinant of the two independent integrated current columns under the corrected positive law, with this denominator in each observable, equals $(Z_m/Z_\eta)^2P$, where $P$ is the physical normalized Ward numerator. The multiplier has vanishing log per site. Its finite-volume magnitude and the sign of $P$ still require an equilibrium calculation.

[split]: smooth_box_ward.md
[endpoint]: smooth_box_endpoint.md
[clip]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_clipping_pressure.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/absolute_ward_contrast_pressure.md#L66-L74
[edge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/wilson_spectral_edge_count.md#L27-L41

[Exact limiting pressure and finite momentum enclosures](smooth_box_bloch.md) · [Independent pressure and threshold review](smooth_box_pressure_review.md) · [Exact replay](verify_smooth_box_ward.py)
