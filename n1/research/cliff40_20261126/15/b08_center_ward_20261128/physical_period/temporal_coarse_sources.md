# Complete fine insertions and coarse fermion contacts at fixed temporal field

Issue 149, cliff40-15, Wilson–Majorana. Li Botao, human operator. OpenAI Codex, calculation. Input `376a17dd18fd5b2bacc778f0ed98f2a8ee03b77f`. Hold the complete fine temporal link field $T$ fixed. In the [temporal marginal theorem](temporal_marginal.md), $Z_m(T)>0$ is the spatial integral of the original oriented Wilson–Majorana vacuum at bare mass $m$. For $2k$ fine insertions, $Z_{F_k}(T)$ integrates the comass of the unnormalized alternating coefficient. With that theorem's positive floor $h$ and exceptional probability $\varepsilon<1/2$,
$$
 \frac{Z_{F_k}(T)}{Z_m(T)}\le
 \frac{h^{-k}}{(1-\varepsilon)(1-2\varepsilon)} .
$$
Every bound below is uniform in $T$. Apply the original normalized gauge and fermion kernels to any compatible prefix. Integrate the terminal fermion. Every kernel has total integral one over its outgoing variables. The denominator remains $Z_m(T)$. [Normalized composition and source contacts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/435e5522e6c81bc9a73b5d9414f9bf97cce60195/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/all_real_tiled_sources.md)

**Sampled operators.** Write $L_j$ for the product of the first $j$ blocking factors in this paragraph, as in the composition theorem, with $L_0=1$. On the common good spatial event let $h_j$ be the lower bound for the Hermitian part of the retained fermion operator after step $j$. The one-step square gives $h_0=h$ and $h_j=(L_j/L_{j-1})h_{j-1}/(1+h_{j-1})$. Since each factor is at least three,
$$
 h_j^{-1}=(h L_j)^{-1}
       +\sum_{\substack{0\le i<j\\\mathrm{block\ prefixes}}}\frac{L_i}{L_j}
 \le (h L_j)^{-1}+\frac{1-3^{-j}}2 .
$$
Every retained operator with $hL_j\ge2$ and every subsequent lift has Hermitian part at least $I$ on this event, simultaneously for every outgoing gauge history. At fixed $T$, its complement has probability at most $\varepsilon$ under each of the original absolute vacuum and fine comass laws. For the interior running interval of the temporal marginal theorem, $h\ge c/\beta$ and $\varepsilon\le e^{-c'\beta^2}$ with $c,c'>0$. The source also gives its wider boundary interval with $h\ge c(18\beta+24)^{-7/6}$ and $\varepsilon\le N^{-p}$ for any prescribed $p>0$ after the stated endpoint adjustment. These estimates concern the original normalized history and its fine weight. [Schur identity and first-step estimate](neumann_second_lift.md)

**Bilinear source.** Keep any selected layers from $s$ through $j$, $1\le s\le j$, and $2p$ unit fine rows. A complex skew bilinear source on the selected coarse layers has action coefficient $1/2$ as in the original Gaussian. Let $r$ be an upper bound for half its trace norm. The rows, source, and a multiplicative gauge observation of modulus at most one may depend on the whole history. Compare its full normalized insertion with the integral in which the fine-field term in the coarse fermions is set to zero. Both integrals include the same observation, fine insertions, normalized history-dependent fluctuation contact, and the same original signed vacuum.

The charge-stripped transfer from each preceding layer is its own path contraction divided by the square root of the step factor. Its norm is at most $1/\sqrt3$. The coarse innovation at each step has contact norm at most $1/3$. On a direct sum of layers the geometric series for this one-sided shift bounds the joint contact norm by
$$
 b=\frac1{3(1-1/\sqrt3)^2}.
$$
The squared norm of the fine-to-selected mean map is at most the sum of $1/L_t$ over the selected layers $t$, hence at most $3/(2L_s)$. Put $d=3/(2hL_s)$. The absolute difference of the two normalized insertions is at most
$$
 \boxed{\quad
 \frac{h^{-p}e^{rb}(e^{rd}-1)}
 {(1-\varepsilon)(1-2\varepsilon)} .\quad}
$$

For the calculation, first retain a monomial of $2q$ orthonormal coarse rows from the unitary skew canonical form of the bilinear source. Restrict the fluctuation contact to their span and make a second unitary change of basis, now on these $2q$ rows alone. Alternation multiplies the whole coefficient by a unit phase. The restricted contact has $q$ skew pairs of modulus at most $b$. Only choices of $k$ whole pairs for the fine mean survive Wick expansion, with at most $\binom qk$ choices. The original $2p$ fine rows stay fixed. The product of norms of the $2k$ induced fine rows costs at most $(3/(2L_s))^k$. Use the fine comass of order $2(p+k)$ before signed division, including on singular fields. The terms with $k=0$ cancel. The remaining normalized coefficient is bounded by
$$
 \frac{h^{-p}[(b+d)^q-b^q]}{(1-\varepsilon)(1-2\varepsilon)}.
$$
The absolute products of $q$ distinct pair coefficients of the original source sum to at most $r^q/q!$. Summing over $q$ gives the displayed bound. In the interior running interval, bounded $r$ and $L_s/\beta^{p+1}\to\infty$ give absolute convergence to the corresponding contact integral for fixed $p$. Constant ratio three is allowed.

At $p=0$ with no external mark, both normalized generating functions equal one at zero source. Each differs from one by at most $(e^{r(b+d)}-1)/[(1-\varepsilon)(1-2\varepsilon)]$. If this is at most $1/2$, both logarithms with value zero at the origin exist. Their difference is at most twice the boxed bound by integrating the reciprocal along the segment between the two values.

**Two physical Ward histories.** For each full spatially averaged source and spatially summed sink, the product of their Hilbert–Schmidt norms is at most 96. This remains true for each centered row by its two absolute half weights. Contracting their common spin output and the unitary readout costs at most this same product by Cauchy–Schwarz. Apply the preceding monomial bound with one pair of fine rows to each history, and allow coarse source radii $r_1,r_2$. Telescoping the two ordered terms of either original polynomial bounds its absolute change, in units of $Z_m(T_1)Z_m(T_2)$, by
$$
 2\left[\frac{96}{h(1-\varepsilon)(1-2\varepsilon)}\right]^2
 e^{(r_1+r_2)b}\left(e^{(r_1+r_2)d}-1\right).
$$
For a bounded observation coupling the two histories, use the same expansion before taking the integrals and bound its absolute value by one. The result also holds after integrating the two original temporal fields against their positive signed marginals. For bounded source radii and $L_s/\beta^3\to\infty$, this absolute error tends to zero in signed vacuum units. The original current-squared divisor and the two endpoint signs still require separate control. [Physical row norms and original two-history products](../reviews/open_temporal_slab.md)

[Independent proof, exceptional-set error and connected coefficients](../reviews/temporal_coarse_contact.md) · [Exact complex-frame and singular-vacuum fixtures](../reviews/check_temporal_coarse_contact.py)
