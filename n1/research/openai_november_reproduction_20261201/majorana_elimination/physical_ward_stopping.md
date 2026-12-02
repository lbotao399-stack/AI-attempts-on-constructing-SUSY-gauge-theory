# Original signed normalization by stopping at one net positive vacuum

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [1f5ec371](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1f5ec3714c84b8b4b4f7eb52bc04a9437697d02e). Keep the original thermal field, mass, oriented Pfaffian $p$, undivided marks $p_R$, and positive clipped weight $H_a$ of [the heat-bath calculation](physical_ward_heat_baths.md). In particular the marks include electric and magnetic leaves, spatial sums and centered time differences before integration. The November [source transport](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78) and [marked vacuum comparison](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77) require division by the same physical partition in every column.

## One stopped source polynomial

Use independent fields from the law of $H_a e^{-\beta E}$ normalized by $Z_{\rm clip}$. At each draw use an independent uniform number in $[0,1]$. Record a step $X=\operatorname{sgn}p$ if this number is less than $|p|/H_a$, and $X=0$ otherwise. Record the reward $Y_R=p_R/H_a$ on **every** draw, including holds. Thus
$$
 \mu=\mathbb E X=Z_m/Z_{\rm clip}>0,\qquad
 \alpha=\mathbb E X^2=Z_{\rm abs}/Z_{\rm clip},\qquad
 \theta_R=\mathbb E Y_R/\mu=\frac{1}{Z_m}\int p_R e^{-\beta E}dU .
$$
The algorithm uses none of these partition values. Let $T$ be the first draw when the sum of the steps reaches $+1$, and return the sum $\widehat Y_R$ of the rewards through that draw. For any $n$ the event $T>n$ implies that the sum at $n$ is nonpositive because upward jumps have size one. The exponential Markov bound for independent steps in $[-1,1]$ gives $\Pr(T>n)\le e^{-n\mu^2/2}$ (Hoeffding's inequality). In particular every moment of $T$ exists at each cutoff. The sum of the stopped steps equals one. Since the event of taking draw $i$ depends only on earlier draws, summing first moments gives $\mathbb E T=\mu^{-1}$ and $\mathbb E\widehat Y_R=\theta_R$.

Use the same step and same field for every mark in one history. The centered increments $Y_R-\theta_R X$ have zero mean and the stopped sum is $\widehat Y_R-\theta_R$. Cross terms at different draws vanish by conditioning on the past of the later draw. Summing the diagonal terms yields the exact complex covariance
$$
 \mathbb E[(\widehat Y_R-\theta_R)\overline{(\widehat Y_{R'}-\theta_{R'})}]
   =\mu^{-1}\mathbb E[(Y_R-\theta_R X)\overline{(Y_{R'}-\theta_{R'}X)}].
 \tag{1}
$$
This includes the correlation between the mark and the sign on the same field. Using the constant reward one gives
$$
 \mathbb E T^2=\mu^{-2}+(\alpha-\mu^2)\mu^{-3}.
 \tag{2}
$$
A pointwise family bound $\|(p_R/H_a)_R\|\le M$ in any of the original coefficient norms gives the simultaneous bound $\|(\widehat Y_R)_R\|\le MT$. This includes the maximum over degrees and orthonormal frames with weight $a^j$ on degree $2j$, where $M=1$ by the paired singular-value product. Fixed source labels or measurable frame selections must be used consistently at every draw. It includes the sums of terminal blades in [the full source estimate (4)–(5)](physical_clipped_source_locality.md) after the original contact is factored out. The geometric and separation factors in those envelopes are paid once per history.

For the signed Ward determinants use two independent stopped paths, measuring all required marks together on each path. Take the products of their returned rows in the [original determinant order (5)](regular_reference_ward_moments.md). The means are $P/Z_m^2$ and $\widehat\delta/Z_m^2$. The second moment of either is at most $4 M^4(\mathbb E T^2)^2$ for a common absolute row envelope $M$. This uses unbiased products with a separate path for each factor. Starting with exact independent fields from the original absolute law also works: use $X=\operatorname{sgn}p$ and the finite-variance row from [the candidate estimator](physical_ward_heat_baths.md) in its joint law with the starting field. Equation (1) only requires independent repetitions of the pair and finite second moment. In that version $\mu=Z_m/Z_{\rm abs}$ and $\alpha=1$.

## Cost on the two mass regimes

On the [all-period angular strip](all_period_clipped_normalization.md), $1\le1/\mu\le1+C_b e^{-c_b\beta^2}$. Since $\mu\le\alpha\le1$, (2) gives $\mathbb E T^2\le1+C_b' e^{-c_b\beta^2}$. The stopped mark equals its first clipped reward when $T=1$. In fact
$$
 \Pr(T>1)=1-(\alpha+\mu)/2\le 1-\mu,\qquad
 \mathbb E\|\widehat Y-Y_1\|^2\le M^2\mathbb E(T-1)^2
                \le C_b M^2 e^{-c_b\beta^2}.
$$
More generally let $q$ be any real order in $[1,\kappa_b\beta^2]$, with $\kappa_b>0$ sufficiently small. Each draw fails to be $+1$ with probability $\epsilon\le C_b e^{-c_b\beta^2}$. When $T>n$, at least $n/2$ of the first $n$ draws have failed. Independence gives $\Pr(T>n)\le(2\sqrt\epsilon)^n$. Since $n+1\le2^n$ for $n\ge1$,
$$
 \mathbb E T^q-1\le\sum_{n\ge1\;\mathrm{draws}}(n+1)^q(2\sqrt\epsilon)^n
 \le C_b e^{-c_b'\beta^2}.
$$
Consequently the signed estimator of the entire source polynomial satisfies the same $q$th moment bound times $M^q$, including at negative mass on this strip.

Together with the row envelope at $t=N/3$, this proves the same separated second-moment scale as [the absolute-law estimator (3)](physical_ward_heat_baths.md) in **true signed vacuum units**. At $m=-d=-1/2592$ take any fixed $0<a\le d$. The [fixed-endpoint clipping pressure (1)](physical_clipping_pressure.md) gives
$$
 0\le\log\mathbb E T\le C N^4(\beta^{-1/5}+N^{-1}),\qquad
 \mathbb E T^2\le 2\exp[3C N^4(\beta^{-1/5}+N^{-1})].
$$
In particular the logarithmic overhead per lattice site vanishes. The bound does not control the overhead on the time scale $N$. It counts exact independent input fields. At finite cutoff these can in principle be obtained by rejection from fundamental Haar since $e^{-\beta E}H_a\le9^{6N^4}$ and the partition is positive. No mixing time or practical bound for producing those input fields follows. The determinant sign and the lower-side margin at the prescribed time remain open.

## Sampling the original mass at a regular finite cutoff

Take independent copies $A,D$ of the numerator and denominator estimators respectively (one draw from each of their own distributions), in any common units. Write $u=\mathbb E A$ and $d=\mathbb E D\ne0$, taking the prescribed real spin readings. Additional copies below are all independent. A single ratio of the two random readings can have poles. The following estimator has finite second moment at each regular cutoff and does not require a supplied value of $|d|$.

At step $i$ use $Z_i=D_{i,1}D_{i,2}$ from independent denominator draws. Then $\mathbb E Z_i=d^2$ and $\mathbb E Z_i^2=(\mathbb E D^2)^2<\infty$. Independently take a positive integer $J$ with probability $\pi_j=4/[j(j+1)(j+2)]$. Its tail at $j$ is $2/[j(j+1)]$ and $\mathbb E J=2$. Put $c_i=1/\sqrt i$. Return
$$
 A D\,\frac{c_J}{\pi_J}\prod_{i=1}^{J-1}(1-c_i Z_i).
 \tag{3}
$$
The second moment of the last two factors, excluding $A D$, equals
$$
 \sum_{j\ge1\;\mathrm{stopping\ indices}}\frac{c_j^2}{\pi_j}
    \prod_{i=1}^{j-1}
       [1-2c_i d^2+c_i^2\mathbb E Z_i^2].
$$
Eventually each bracket is at most $e^{-c_i d^2}$. The tail of the product is bounded by $C_d e^{-c_d\sqrt j}$, which proves convergence. This also justifies integration of (3). The product of the means through step $j-1$ minus that through step $j$ equals $c_j d^2\prod_{i<j}(1-c_i d^2)$. The last product tends to zero, so telescoping gives mean $u/d$ for (3). The expected number of additional denominator estimates inside the product is two. The variance constant depends on $d$ and the physical second moments. Neither regularity at the negative endpoint nor a uniform mass margin follows from this pointwise construction.

[Exact finite replay](check_physical_ward_sampling.py). Distinct OpenAI Codex AI reviewer `transfer_review` supplied the regular quotient estimator and checked the stopped covariance, fixed-endpoint cost and sign scope.
