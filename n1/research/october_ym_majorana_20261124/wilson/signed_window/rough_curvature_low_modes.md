# An all-plaquette exponential bound and curvature-weighted Wilson low modes

Human operator Li Botao. Calculation by OpenAI Codex. Use the original cubic thermal Wilson–Majorana regulator at $\beta=4/g^2=4\log N/K$, fixed $K>0$. Let the sea mass be in the [five-mode signed interval](five_mode_link_window.md), $-b/\beta\le m\le1/2592$, with $b$ fixed strictly below its limiting coefficient. Let $F_j$ be the comass of the original unnormalized complementary tensor of degree $2j$, including exact kernels, and let $\mathbb P_j$ denote the positive probability with density proportional to $e^{-\beta E}F_j$. For $j=0$ this is the absolute vacuum. For a fundamental plaquette $p$ set $Y_p=\beta(1-\operatorname{tr}_{\bf2}U_p/2)$. For *every* set $S$ of different fine plaquettes, regardless of orientations, diameter or cardinality, and $0<s<1/2$,
$$
 \mathbb E_j\exp\left(s\sum_{p\in S}Y_p\right)
 \le C_b(C_b\beta)^j(1-2s)^{-3|S|/4} .                     \tag{1}
$$
The prefactor is incurred once, independently of $|S|$. The same estimate bounds the unnormalized positive numerator divided by the physical signed partition, with a change of the fixed constants.

**Comparison in the changed action.** First place all marks in planes containing a specified axis. Increase the action weight by $\exp(s\sum_{p\in S}Y_p)$, thus changing those plaquette stiffnesses to $(1-s)\beta$. The [local signed-window proof](sign.md) and [seam approximation](spin_seams_and_thermal_parity.md) hold with unchanged estimates for any independently prescribed plaquette stiffnesses in $[0,\beta]$. Indeed its only conditional Wilson-weight input is the upper bound $6\beta$ on the magnitude of the linear quaternion staple; its fixed favorable-half-arc lower bound follows with this same upper bound. The disjoint private-edge tests, box geometry and the common finite-degree polynomial for all seams do not depend on the stiffness array. This also applies to the original comass probability of the changed action. Consequently its unnormalized comass integral is at most $C_b(C_b\beta)^j$ times its signed partition, and its signed partition differs by a $1+O(e^{-c_b(\log N)^2})$ relative factor from that with just the chosen axis antiperiodic. The unchanged physical vacuum has the same comparison once. On this axis the [temporal electric insertion bound (3)–(4)](temporal_plaquette_transfer.md) bounds the ratio of changed to unchanged signed partitions in modulus by $(1-s)^{-3|S|/2}$, including arbitrary sets of slabs. The electric kernels may depend on the time slice. Their positive relative multipliers have the stated norm and Schatten Hölder uses the unchanged physical transfer. This argument never inserts an exponential unbounded in $|S|$ into an error estimate between the *unchanged* signed and absolute laws. For $\mathbb P_j$ the lower bound on its normalization is $9^{-j}$ times the physical signed partition, since all singular values are at most 9. Vanishing comass causes no problem.

For each of the four axes take all the marked plaquettes incident on that axis. Every mark occurs twice. Put coefficient $s/2$ on its two copies and apply Hölder with exponent four to these four factors in the original positive comass law. The single-axis estimate at $2s$, raised to the one-fourth power and multiplied over directions, proves (1). Equivalently apply the same Hölder step to the finite positive measure divided by the signed partition to obtain its asserted version. For temporal-axis sets alone the original signed vacuum insertion bound is valid at *every* real mass in the transfer interval, even beyond the absolute-measure comparisons used here.

**High-probability sparse curvature on boxes.** At a site $x$ let $Y(x)$ be the maximum of $Y_p$ over its incident fine plaquettes, counting both orientations by the same trace. Any fixed additional radius in this definition changes only numerical constants below. For any fixed source degree $2j$ and desired power $D>0$ there is an event of $\mathbb P_j$-probability at least $1-N^{-D}$ on which all of the following estimates hold. Partition the periodic lattice in rectangular boxes of comparable side lengths $\ell,\ldots,2\ell$, with $\ell=\lceil\beta^{3/8}\rceil$. Use disjoint intervals of these lengths in each axis. A fixed box meets at most $C\ell^4$ distinct relevant faces. By (1) a prescribed $k$ of them all have $Y_p>t$ with probability at most $C_b(C_b\beta)^j e^{-(s t-c_s)k}$, $c_s=-\tfrac34\log(1-2s)$. Fix, for example, $s=1/6$. Counting subsets bounds the probability that a box has at least $k$ such faces by
$$
 C_b(C_b\beta)^j\left(\frac{Ce\ell^4}{k}\right)^k e^{-(s t-c_s)k}.
$$
For $t\ge t_0$ large enough choose $k$ the ceiling of the larger of $C'\ell^4 e^{-s t/2}$ and $C_{D,j,K}\beta/t$ (no event to bound if this exceeds the number of faces). Its probability is at most $N^{-D-6}$ on increasing the constants, using $k s t/4\ge (D+7)\log N$. Apply this to the dyadic levels $t_0 2^r\le 2\beta$ and every box. Since $Y_p\le2\beta$ there are $O(\log\beta)$ relevant levels and at most $N^4$ boxes. Each face contributes to a bounded number of sites, and $\beta/t\ge1/2$ absorbs the integer ceiling. Thus simultaneously each box has at most
$$
 C_{D,j,K,b}\big(\ell^4 e^{-c t}+\beta/t\big)
 \tag{2}
$$
sites with $Y(x)>t$, for every real $t_0\le t\le2\beta$ after halving the dyadic exponent constant. The same event has exceptional positive source weight divided by the signed partition at most $N^{-D}$ by starting at a larger desired power.

**All normalized low vectors on the same event.** On the sampled links let $P$ be the left or right singular projection at threshold $u$ of the complete original Wilson Dirac matrix at mass $-\delta$, $\delta\ge0$, or of that matrix plus its positive repeated terminal pin for an arbitrary history. The sea remains as above. The tested operator mass may either coincide with the sea or be chosen independently. Assume $\delta+u\le M/\beta$ with any fixed $M$. On the event just proved, uniformly over the entire singular subspace, all these thresholds, and histories,
$$
 \|\mathbf1_{Y>t}P\|^2\le C_{D,j,K,b,M}\left[e^{-ct}+(\beta t)^{-1/2}\right],
 \qquad t_0\le t\le2\beta .                                        \tag{3}
$$
In particular for a fixed hard fundamental defect $1-q>h>0$ the squared norm costs $C_h/\beta$. No volume or singular-subspace rank multiplies this bound. The same conclusions hold when the site multiplier tests an adjoint chord, using $\|1-\operatorname{Ad} U_p\|^2\le8(1-q_p)$.

To prove this, take any $\psi=P\psi$ of unit norm and $f(x)=|\psi(x)|$. Its total scalar nearest-neighbor energy is at most the total covariant difference energy, which is at most $2(\delta+u)$ by the [Wilson real-part bound](../mass_root/physical_low_rank.md), including either singular side and the pin. On each rectangular box $B$ the discrete Sobolev–Poincaré inequality in dimension four gives
$$
 \left(\sum_{x\in B}|f(x)-\bar f_B|^4\right)^{1/2}
 \le C\sum_{xy\ {\rm internal\ bonds\ of}\ B}|f(x)-f(y)|^2 .
$$
Here the bar is its counting mean. One derivation extends the array by even reflection through the boundary site planes, multiplied by a piecewise linear cutoff equal to one on $B$ and of slope $C/\ell$, supported within a bounded number of reflected boxes. The extra cutoff term is bounded by $C\ell^{-2}\sum_B|f-\bar f_B|^2$, which the ordinary box Poincaré inequality absorbs. The global discrete $\ell^4$ Sobolev bound follows by multilinear interpolation on unit cubes and the continuum $\dot H^1(\mathbb R^4)\hookrightarrow L^4$ inequality: on a unit cube equivalence of norms of multilinear polynomials bounds the fourth powers of all corner values by the $L^4$ integral, and its integrated squared gradient is bounded by the sum of squared edge differences. Summing cubes proves the stated scale-independent estimate.

If $k$ sites of $B$ are marked then the constant piece contributes at most $2k|B|^{-1}\sum_B f^2$, and Cauchy–Schwarz with the displayed estimate bounds the fluctuation contribution by $C\sqrt{k}$ times the internal scalar energy. Summing boxes, (2) bounds the total by
$$
 C\{ e^{-ct}+\beta/(t\ell^4)
 +(\delta+u)[\ell^2e^{-ct/2}+\sqrt{\beta/t}]\}.
$$
Since $\ell^4$ is comparable to $\beta^{3/2}$ this implies (3). The event and its constants do not use the individual vector.

Integrating the squared-mass tail of every such vector gives, on the very same event,
$$
 \|Y^{1/2}P\|^2\le C,
 \qquad
 \lim_{T\to\infty}\limsup_{N\to\infty}
 \sup_{\rm event}\|Y^{p/2}\mathbf1_{Y>T}P\|^2=0\quad(0<p<1).
 \tag{4}
$$
Indeed $\int_1^{2\beta}(\beta t)^{-1/2}dt\le2\sqrt2$ for $p=1$. With weight $p t^{p-1}$ this integral from $T$ tends to zero as $N\to\infty$ for $p<1$; include also the boundary term $T^p\|\mathbf1_{Y>T}P\|^2$. The exponential tails then tend to zero as $T\to\infty$. The complement has arbitrarily small polynomial probability and $Y\le2\beta$, so the same bounded expectation and uniform integrability conclusions hold under each stated normalized comass law. In particular the norm of multiplication by a rooted clover adjoint chord divided by the physical $g$, applied to any of these low spinor vectors, has a common bound. This is a curvature-weighted spectral estimate with the complete spin/color space. At a bare mass inside its strict accretive region a threshold beneath that gap already has zero projection on the good boxes. Equations (3)–(4) also treat general $M$ and independently tested valence masses where this gap argument gives no exclusion. The sea at the negative on-shell coefficient and the inverse singular amplitudes entering a full normalized Ward defect remain outside this result.
