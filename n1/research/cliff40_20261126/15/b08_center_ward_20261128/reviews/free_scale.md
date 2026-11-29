# Independent review of free-thermal scaling on the complete mass cap

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review, 29 November 2026 in Los Angeles. Original Wilson–Majorana B08.3, issue 149, input `6e6b8a885167a7d4005d531344b4b8f713c34380`. The coordinating author proposed removing the known free Pfaffian ratio from the positive endpoint estimator and using an action tail. I obtain the same exponent $1/4$ on the entire original signed cap by using the free inverse-square moment.

Let $a=1/2592$, $|m|\le a$, $V=N^4$, $\beta=4\log N$ and $Q_m$ the oriented Pfaffian at mass $m$ on the identity field with the original thermal seam. Let $P_a$ be the field-dependent positively oriented Pfaffian at $a$. The [box sampler](boundary_sampling.md) draws its exact normalized physical law independently. A single-history quotient by $P_a$, multiplied by $Q_a/Q_m$, preserves its mass-dependent expectation up to that known positive factor. For two independent histories the signed mean of the scaled estimator is the original unnormalized Ward numerator or determinant divided by $(Z_N(a)Q_m/Q_a)^2$.

**Free singular amplitudes.** At free thermal momentum $p$ in $[-\pi,\pi]^4$ let $w_\mu=1-\cos p_\mu$, for the four coordinate axes. The squared free singular amplitude is

$$
 m^2+2(1+m)\sum_{\substack{\mu\\\mathrm{axes}}}w_\mu
   +2\sum_{\substack{\mu<\nu\\\mathrm{axes}}}w_\mu w_\nu
 \ge m^2+4(1-a)|p|^2/\pi^2 .
$$

Since $|p_0|\ge\pi/N$, every free paired amplitude $t_j(m)$, ordered from smallest to largest, is at least $2\sqrt{1-a}/N$ on the whole cap. The free Pfaffian is positive throughout by continuation from $a$ without a zero. For $0<u\le1$, a thermal momentum with amplitude at most $u$ has every coordinate in an interval of length $C u$. The grid with spacing $2\pi/N$ has at most $(1+CNu)^4$ such momenta, each with six singular pairs. Below $2\sqrt{1-a}/N$ the count is zero. Above this value the count is at most $C V u^4$. The free norm is at most $8+a$. Integrating the count now gives uniform bounds

$$
 \sum_{\substack{j\\\mathrm{singular\ pairs}}}t_j(m)^{-2}
 \le 6V+2CV\int_0^1u^4u^{-3}\,du\le C'V,
 \qquad |\log Q_m|\le C'V .
$$

The second estimate uses the same count against $du/u$ for the negative log and the operator norm for the positive log.

**Deterministic estimate at bounded action.** Let $E$ be the total single-history Wilson plaquette price, and impose $E\le JV/\beta$ for fixed $J$. Write $s_j(m)$ for the interacting singular pairs in increasing order. The [transported packet residual, equation (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d9e9f4941e37b3d30933a5b48a2433fb2cb790c1/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/all_mass_source_spectra.md) is independent of the valence mass, since the mass multiplication cancels between the operator acting on the packet and its free symbol. With width of order $\beta^{1/4}$ the squared residual averaged over packet centers is at most $C_J\beta^{-1/2}$, uniformly in the flat momentum. The [finite thermal momentum resolution and sorting argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5fcc16b39a210ae8d720b6d46d0ddf06d22d99f4/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_wilson_pfaffian_sandwich.md) then gives

$$
 \sum_{\substack{j\\\mathrm{singular\ pairs}}}|s_j(m)-t_j(m)|^2
 \le C_J V\beta^{-1/2}.
$$

Indeed weighting the packet spectral measures by the free signed eigenvalues gives the two empirical spectra as marginals. Taking absolute values decreases the squared transport cost. Repeated singular pairs and sorted matching give exactly the displayed multiplicity. The earlier pressure assertions have additional mass hypotheses; only this mass-independent packet argument is used.

Use $s/t\le\exp(|s-t|/t)$ for $s\ge0$, $t>0$. For any subset $I$ of singular-pair labels,

$$
 \prod_{j\in I}\frac{s_j(m)}{t_j(m)}
 \le \exp\!\left[
  \left(\sum_{\substack{j\\\mathrm{singular\ pairs}}}|s_j(m)-t_j(m)|^2\right)^{1/2}
  \left(\sum_{\substack{j\\\mathrm{singular\ pairs}}}t_j(m)^{-2}\right)^{1/2}
 \right]
 \le e^{C_J V\beta^{-1/4}}.
$$

Taking all but the first pair bounds the full two-gluino cofactor norm by $Q_m [N/(2\sqrt{1-a})]e^{C_J V\beta^{-1/4}}$. This bound includes singular interacting fields. At either endpoint $t_1(m)\ge a$ gives the smaller prefactor $1/a$. At the positive reference the free and interacting amplitudes both exceed or equal $a$ by accretivity. Applying the $1/a$ Lipschitz bound for the logarithm and Cauchy–Schwarz gives $Q_a/P_a\le e^{C_{a,J}V\beta^{-1/4}}$ on the same event. These estimates preserve the independent source and sink spin contractions and the complete finite clover. The polynomial factors from a point probe, spatial sum and one missing pair can be absorbed into this exponential along the original sequence. Consequently the scaled two-history kernel has absolute value bounded by $e^{C_{a,J} V\beta^{-1/4}}$ if both histories satisfy the action bound. This applies before any spatial probe averaging and hence to the positive and negative parts as well.

**Large-action contribution.** For positive-reference probability, accretivity and the elementary upper norm give

$$
 \Pr_a(E>JV/\beta)
 \le \left(\frac{8+a}{a}\right)^{6V}
       e^{-JV/2}\frac{Z_{\rm g}(\beta/2)}{Z_{\rm g}(\beta)}
 \le e^{(-J/2+C_a)V}.
$$

The last ratio is bounded by $e^{CV}$: the temporal plaquette forest bounds the numerator and fixing a spanning tree to identity, then integrating the remaining links in balls of radius $\beta^{-1/2}$, bounds the denominator below. In the balls the price of every plaquette is at most $8/\beta$ and their Haar cost per link is at most $\tfrac32\log\beta+O(1)$ in the negative log. The $O(N^3\log\beta)$ cut term is $o(V)$. This uses the [same unnormalized Wilson partition](../absolute_weight.md).

On arbitrary pairs the [positive-reference cofactor bound](boundary_sampling.md) and $|\log Q_m|+|\log Q_a|\le CV$ give absolute scaled kernel at most $e^{C_a V}$ after enlarging the constant to cover the spatial prefactors. Choose a fixed $J$ large enough that its squared supremum times the probability of either bad history is at most $e^{-V}$ for large $N$. Combining both regions gives, for every prescribed $m$ on the entire cap, with a common constant,

$$
 \mathbb E_{a,a}\left|
    \frac{K_m}{P_a(U_1)P_a(U_2)}
    \left(\frac{Q_a}{Q_m}\right)^2
    \right|^2\le e^{C_a V\beta^{-1/4}} .
$$

Here $K_m$ is the original signed two-history kernel; replacing it with either pointwise sign part preserves the bound. The empirical mean on $n$ independent pairs has root mean square absolute error at most $e^{C_a V\beta^{-1/4}/2}/\sqrt n$ in the stated free units. The expected operation count per pair is $N^{O(1)}e^{O_a(N^3\beta)}$ in the exact arithmetic model. At fixed absolute accuracy the logarithm of the resulting sufficient expected cost is $o(V)$.

**Simultaneous signed curves.** For the free thermal Pfaffian, differentiation on the whole cap gives

$$
 |\partial_m\log Q_m|
 =\tfrac12|\operatorname{Tr}D_{\rm free}(m)^{-1}|
 \le\sum_{\substack{j\\\mathrm{singular\ pairs}}}t_j(m)^{-1}\le C V
$$

by the free inverse-square bound. Partition the cap into $\lceil2aV\rceil$ equal intervals. On each interval the maximum of $Q_m^2$ divided by its minimum is bounded by $e^{2C}$ independently of $N$. For the signed numerator or determinant the error of the scaled sample mean is a real polynomial of degree at most $d=12V$ divided by $Q_m^2$: the positive-reference law is fixed, and the original raw two-history cofactors and their true means are polynomials. On each small interval take an equidistant grid with $2d^2$ subdivisions including both endpoints. The [rescaled Markov grid bound](boundary_sampling.md) gives a supremum bound on the polynomial by twice its largest grid value. Restoring the free denominator bounds the supremum of the absolute scaled error by $2e^{2C}$ times its largest value on these same nodes. The whole cap uses $O(V^3)$ grid nodes. The squared maximum is bounded by the sum of squares, so the expectation of the squared supremum error for both complete signed curves is at most

$$
 \frac{C V^3}{n}\exp(C_a V\beta^{-1/4}) .
$$

The same sample of $n$ independent pairs thus gives fixed root mean square accuracy simultaneously throughout the original signed mass interval in the stated free units, at a sufficient expected cost with logarithm $o(V)$. This polynomial-grid assertion concerns the signed kernels before taking their positive or negative parts.

**Physical partition.** The [signed fixed-mass pressure theorem, equation (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0566752f6c6aba814ea1c05856272d2259961f9c/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md) applies uniformly on this compact subset of $(-1,\infty)$ with $K_0=1$. Here $F(I,m)$ denotes its canonically normalized positive one-step Fock density at the identity spatial links. Fixing all spacetime links to identity leaves the ordinary fermionic thermal trace $Q_m=\operatorname{Tr}F(I,m)^N$. In particular the temporal gauge twist is identity and the antiperiodic spin seam implements an ordinary trace. The physical interacting $Z_N(m)$ still includes integration of its gauge holonomy. The $6N^3$ fermion modes give

$$
 0\le\log Q_m-N\log\|F(I,m)\|\le6N^3\log2 .
$$

Inserting this in (1) at $m$ and at $a$ cancels the same pure gauge partition and shows that for one fixed $C_a$ and all sufficiently large admissible $N$,

$$
 e^{-L_N}\le H_m:=\frac{Z_N(m)Q_a}{Z_N(a)Q_m}\le e^{L_N},
 \qquad L_N=C_a(V\beta^{-1/15}+N^3).
$$

The rescaled signed vacuum estimator on one history is $(\operatorname{Pf}_m/P_a)(Q_a/Q_m)$; its mean is $H_m$. The same good-action proof as for the cofactor uses all singular pairs and its arbitrary-field vacuum ratio is bounded by one before free scaling. Thus its second moment satisfies the same $e^{C_a V\beta^{-1/4}}$ estimate. For vacuum errors the polynomial-grid argument above applies with denominator $Q_m$ and numerator of degree at most $6V$. Each independent pair can provide its first history for this vacuum estimate while the pair supplies the two signed kernels.

For either kernel write $x_m$ for its true mean in the stated free units, and $\widehat x_m,\widehat H_m$ for the sample means. The physical normalized signed curve is $x_m/H_m^2$. Set $\ell=e^{-L_N}$ and divide $\widehat x_m$ by $\max(\widehat H_m,\ell)^2$. Since $H_m\ge\ell$, flooring reduces the absolute vacuum error. Since $u\mapsto u^{-2}$ is $2\ell^{-3}$-Lipschitz on $[\ell,\infty)$, the physical error at each mass obeys

$$
 \left|\frac{\widehat x_m}{\max(\widehat H_m,\ell)^2}
              -\frac{x_m}{H_m^2}\right|
 \le\ell^{-2}|\widehat x_m-x_m|+
        2\ell^{-3}|x_m|\,|\widehat H_m-H_m| .
$$

Taking the supremum on the cap and its $L^2$ norm under the independent proposal pairs, the signed and vacuum grid bounds and $\sup_m |x_m|\le e^{C_a V\beta^{-1/4}}$ show that the squared error is bounded in expectation by $e^{C'_a(V\beta^{-1/15}+N^3)}/n$. This holds for both signed physical curves. The denominator estimator also has squared relative error uniformly bounded on this scale by the same floor on $H_m$. No independence between the vacuum and current sample means was used. The nonlinear floored estimator need not be unbiased. For an asymptotic floor independent of the unspecified pressure constant one can use $\ell=\exp[-V\beta^{-1/16}]$ on sufficiently large periods, giving an $e^{O(V\beta^{-1/16})}/n$ bound instead.

Thus fixed absolute root mean square accuracy in the original physical units $Z_N(m)^2$, simultaneously over the signed cap, has a sufficient expected arithmetic cost with logarithm $o(V)$ including exact reference generation. A positive lower bound on the signed endpoint margins remains open. Additional Map 1.5.0 credit is zero.

**Underflow before free rescaling.** I independently checked the coordinator's second trace estimate for the spatially averaged raw two-history kernels divided by the two fieldwise positive-reference Pfaffians. In this calculation write $n=6V$ for the number of singular pairs, $M=8+a$, $B=D_a^\dagger D_a$ and $A=D_m^\dagger D_m$. Their ordered paired eigenvalues are $b_j=s_j(a)^2$ and $t_j=s_j(m)^2$ in increasing order. The [mass-order comparison](boundary_sampling.md) gives $d_j=b_j-t_j\ge0$. Omitting the first pair as required by the cofactor operator norm,

$$
 \sum_{\substack{j>1\\\mathrm{singular\ pairs}}}\frac{d_j}{b_j}
 \ge\frac{\left(\sum_{\substack{j>1\\\mathrm{singular\ pairs}}}d_j\right)^2}
 {\tfrac12\operatorname{Tr}[B(B-A)]}.
$$

Indeed Cauchy–Schwarz gives the denominator $\sum_{j>1}b_jd_j$ with pair counting. Adding the omitted nonnegative term bounds this by $\sum_j b_j^2-\sum_j b_jt_j$. The squared eigenbasis overlap matrix is doubly stochastic, so sorted rearrangement gives $\operatorname{Tr}(BA)\le 2\sum_j b_jt_j$. This proves the displayed direction.

Write the Wilson hopping sum as $K$, with $D_m=(4+m)I-K$, and let $S=(K+K^\dagger)/2$. Each of the four directional hopping terms is unitary; distinct axes cannot return to a site in two steps. Hence $\operatorname{Tr}(K^\dagger K)/(2n)=4$. Complementary spin projections cancel from $S$, which is the sum of the eight signed covariant shifts divided by two. Thus $\operatorname{Tr}S=0$ and $\operatorname{Tr}(S^2)/(2n)=2$. No three-hop path returns at the admitted periods, so $\operatorname{Tr}(S K^\dagger K)=0$. Expanding both factors without exchanging their matrix order gives

$$
 \frac12\operatorname{Tr}[B(B-A)]
 =n(a-m)\{(8+a+m)[(4+a)^2+4]+8(4+a)\}.
$$

The retained sum of $d_j$ is at least $(a-m)[n(8+a+m)-2M]$. For each field, $\log(s_j(m)/s_j(a))\le-d_j/(2b_j)$ for positive $s_j(m)$, with a zero ratio handled directly. Using both histories gives the [unscaled two-history prefactor](boundary_sampling.md) $2(576/a)^2<2^{43}$ times the exponential of a negative number. Uniformly on $-a\le m\le2a/5$ the magnitude of its exponent is at least

$$
 \frac{(3a/5)(8n-2M)^2}
 {n\{(8+2a)[(4+a)^2+4]+8(4+a)\}} .
$$

This increases with $n$ since $(8n-2M)^2/n$ has derivative $64-4M^2/n^2>0$. At $N=36$ its exact value is $10917226270059646394881/14042808314160456960>1118(25/36)>1118\log2$; the fourth Taylor sum of $e^{25/36}$ exceeds two by $43441/40310784$. The complete spatially averaged signed kernels in these fieldwise reference units therefore have magnitude strictly below $2^{-1075}$ throughout $[-a,2a/5]$ for every admitted $N\ge36$. Each rounds to signed zero in binary64 round-to-nearest. Free-rescaled amplitudes and physical normalized moments have different denominators.
