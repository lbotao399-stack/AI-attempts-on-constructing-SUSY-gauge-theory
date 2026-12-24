# Spatial empirical winding concentration in original massless vacuum units

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, C14 and C18 at fixed terminal resolution. Li Botao, operator. OpenAI Codex GPT-6 /root. Input main **69ede0f86d4eaa9cc1ea3e737c133e47cab07399**. 23 December 2026 Pacific time. The missing estimate is a uniform margin for the physical terminal quadratic or the corresponding complete source statistic.

Keep [the original vacuum and terminal top](overlap_winding_vacuum_units_dec23.md): the smooth original gauge product $d\mu_\beta$, single positive adjoint Majorana Pfaffian $p_0$ and its integral $Z_0$, original fixed terminal grid and transported rows, and the physical positive terminal top $p_c\,d\mu_\beta$ with its deterministic contact factor removed. Keep periodic links and spatial spin, antiperiodic time, $N=32b$ with $b=3^i$, $A=N^3$, $V=N^4$, $\ell=1+\log\beta$, and $\beta/\log N$ in a fixed positive compact interval. The contact-stripped normalization is $Y(1)=\int p_c\,d\mu_\beta/Z_0\ge1$.

## 1. An exponentially small tail for spatial empirical tests

For each cutoff take $1\le d\le\beta^{1/400}$ distinct spatial offsets. At their common spatial translate $x$ let $W_x$ be the list of original straight fundamental time windings. Set $dg$ to probability Haar on $SU(2)$. For deterministic weights $0\le a_x\le C_0/A$, $\sum_x a_x=1$, and arbitrary deterministic Borel tests $0\le f_x\le1$ on $SU(2)^d$, define the spatial empirical discrepancy

$$
 \mathcal D=\sum_x a_x\left[f_x(W_x)-\int f_x\,dg^{\otimes d}\right].
$$

The weights can be supported on a prescribed spatial cell of the original terminal grid: its volume is $A/32^3$, so one can take $C_0=32^3$. The law and all rows of the terminal source stay at the original grid. There are $c>0$ and a sufficiently large cutoff, uniform in the tests and offsets, such that

$$
 \boxed{\displaystyle
 \frac{1}{Z_0}\int_{\{|\mathcal D|\ge\beta^{-3/50}\}}p_c\,d\mu_\beta
 \le 2\exp[-c A\beta^{-3/25}/d].}                                      \tag{1}
$$

For the proof use $m=e^{-N^2}$ only in the positive comparison probability $\mathbb P_m$ of [short slab (1)](overlap_short_slab_entropy_dec22.md). Let $E$ be either signed deviation event at threshold $\beta^{-3/50}$, let $w_E=Z_0^{-1}\int_E p_c\,d\mu_\beta$, and condition the physical top on $E$ when $w_E>0$. Suppose $w_E\ge e^{-\kappa A\beta^{-3/25}/d}$ for a fixed positive $\kappa$ chosen below. For this conditional law $P_E$ the pointwise rank bound and original-vacuum comparison of [vacuum units §1](overlap_winding_vacuum_units_dec23.md) give

$$
 h_E:=\log\|dP_E/d\mathbb P_m\|_\infty
 \le C_r[A\beta^{-3/8}\ell+N^2(1+\log N)]
           +\kappa A\beta^{-3/25}/d=o(A).
$$

The complete-top second moment relative to pure gauge has logarithm at most $C V\ell^{33}\beta^{-3/2}$ by [winding law (3)](overlap_winding_law_dec22.md). Conditioning adds at most $2\log(Y(1)/w_E)=o(A)$, using the same vacuum-units comparison on $Y(1)$. Jensen yields the pure-reference relative entropy bound of short slab (1) with the same cutoff-independent constant after enlargement, since $A=o(V\ell^{33}\beta^{-3/2})$. Thus both hypotheses of short slab (1) hold uniformly for these conditional laws.

Apply the proof of [the growing-family estimate (1)](overlap_winding_prediction_budget_dec23.md) with no discrete statistic. This proof uses the pure-reference relative entropy, the likelihood $h_E$ and short slab (3) for the incident deficit budget. It does not use invariance or the unconditioned physical top beyond those inputs. Its first step is the untrimmed slab entropy from [spatial information (5)](overlap_spatial_information_dec22.md), valid for any law satisfying short slab (1). Therefore, at $L=\lceil\beta\ell^2\rceil$,

$$
 \frac1A\sum_x\|P_E(W_x)-dg^{\otimes d}\|_{\rm TV}
 \le C\big[\sqrt{d(h_E/A+\beta^{-1/8}\ell^{40})}
                  +d/\beta+d\beta^{3/4}e^{-c' L/\beta}\big].
$$

The constants are independent of the tests, offsets and $0<\kappa\le1$. Multiplying the bound by $C_0$ bounds $|\mathbb E_{P_E}\mathcal D|$, since the tests take values in $[0,1]$. Excluding the term with $\kappa$, the right side is $o(\beta^{-3/50})$: for the slowest term use $1/16-1/800-3/50=1/800$. The term with $\kappa$ is at most $CC_0\sqrt{\kappa}\,\beta^{-3/50}$. Choose $\kappa$ so $CC_0\sqrt{\kappa}<1/2$. At large cutoff the resulting bound contradicts the sign and threshold of $E$. Thus each signed event has mass less than the postulated lower cutoff. Sum the two masses to get (1). In particular no division by the unknown $Y(1)$ occurs in (1).

## 2. A bound on the squared loss from regular smeared readings

The exceptional-event estimate also holds in the same vacuum units for any nonnegative weight bounded by $p_c$, including each Cayley coefficient and $p_c$ multiplied by the two-list statistic divided by its fixed upper bound. Summing (1) treats all terminal cells, or any deterministic family of $\exp[o(A\beta^{-3/25}/d)]$ fixed tests with a smaller constant in the exponential. This is a bound for prescribed tests. A finite empirical measure has total variation distance one from Haar.

Use a fixed finite list of such empirical readings and let the data be the vector of their uncentered readings. Each coordinate has a deterministic Haar mean. On the complement of the union of (1), these data differ from the vector of Haar means by at most $\beta^{-3/50}$ in each entry. The same comparison works with any prescribed bounded gauge information retained by the predictor. For example let $B$ predict the actual terminal quadratic $\mathcal A$ by inverse fitting, so its loss is $\|1-B\mathcal A\|_{\rm HS}^2$. At each value of the other information suppose $B$ has uniformly bounded operator norm and is uniformly Lipschitz as a function of the empirical readings, in Hilbert–Schmidt norm. Form the predictor $B_0$ by plugging the deterministic Haar means into that same function.

Use the circle identity to get $\|\mathcal A\|_{\rm op}\le1$, including on the positive terminal top where $p_0=0$. In squared difference of outputs the new estimate is

$$
 \frac1{Z_0}\int p_c\,\|(B-B_0)\mathcal A\|_{\rm HS}^2\,d\mu_\beta
       \le C Y(1)\beta^{-3/25}+C\exp[-c A\beta^{-3/25}/d].             \tag{2}
$$

If the list uses different numbers of offsets, take $d$ to be their maximum. The first term is the deterministic Lipschitz bound on the good event integrated in the physical top. The second is the uniform norm bound times (1) summed over the fixed list. The same argument for the difference of squared inverse-fit losses uses the uniform upper bound on $\|1-B\mathcal A\|_{\rm HS}$ and Cauchy–Schwarz pointwise on the good event. It gives $C Y(1)\beta^{-3/50}$ plus an exponentially small absolute error. These estimates preserve the finer conditional means: if a predictor is conditioned on other physical information, its dependence on that information is unrestricted here. The estimate makes no claim about predictors that resolve the shrinking fluctuations of the empirical data with a diverging Lipschitz constant.

The exceptional-event bound (1) applies without avoiding thermal resonance, accidental kernels or charged saturation. In particular one can use an indicator of the fixed safe arc for a folded angle, whose Haar mass is $1/3$. The spatial frequency of these readings in any prescribed terminal spatial cell concentrates at $1/3$ even in the undivided original vacuum units. The two-loop constant-background comparator in [the safe arc estimate](overlap_saturated_radial_arc_dec23.md) has mass at least $3/8$ on that same arc. These are different physical readings, with the precise gap given below. Estimates (1) and (2) concern straight-winding empirical inputs. They supply no uniform bound on $Y(1)$ or the physical terminal gap, and leave the residual and other discarded conditional means, coupled trajectory and C14–C18 open.

The predictor is taken to be defined at all points in the cube of empirical arguments, including the Haar means. For the safe-arc test and $\beta^{-3/50}\le1/48$, the spatial frequency on the good event is at most $17/48$, while the saturated two-loop comparator assigns at least $18/48$ to the arc.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_spatial_winding_concentration_dec23.py
