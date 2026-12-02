# A positive smooth determinant for the complete signed source

Wilson–Majorana B08/C14, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex calculation. The November massive-QCD lemma [`sheer`][qcd] bounds a marked reading by the integral of the coefficient norm times its test bound. The chiral SU(5) [`paid` lemma][su5] keeps the partition of the marked density. We estimate that integral for the original thermal adjoint Majorana coefficients, including every saturation degree.

Let $V=N^4$, $3\mid N$, $\beta=4\log N$ and $p_m$ be the oriented Pfaffian at mass $m$. Its physical signed partition $Z_m>0$ uses the original Wilson weight times Haar. Use the [angular clipping estimate][angular] at any fixed $0<b_0<77/100$, for $-b_0/\beta\le m\le0$ on the bare cap at sufficiently large $N$. That theorem supplies $b=c_{b_0}/\beta>0$ such that for $H_b$, the product of the original singular values clipped below at $b$ counting each skew pair once,
$$
 1\le Z_{H_b}/Z_m\le1+C e^{-c\beta^2}.                               \tag{1}
$$
Use $t=b/4$, $k=\lceil\beta^2+\log_2 V\rceil$, the unmodified thermal Wilson matrix $D_m$ and the positive density
$$
 S_k=\det[(D_m^\dagger D_m)^k+t^{2k}I]^{1/(4k)} .
$$
Write $Z_{S_k}$ for its Wilson partition and $\mathbb E_{S_k}$ for its normalized law. Its absolute normalized signed-target weight and variance satisfy
$$
 \sup_U\left|\frac{Z_{S_k}}{Z_m}\frac{p_m(U)}{S_k(U)}\right|
 \le 1+C e^{-c'\beta^2},\qquad
 \operatorname{Var}_{S_k}\left(\frac{Z_{S_k}}{Z_m}\frac{p_m}{S_k}\right)
 \le C e^{-c'\beta^2}.                                                  \tag{2}
$$
All constants are uniform in the prescribed mass interval. Indeed for a singular value $\sigma$, the positive $2k$-root of $\sigma^{2k}+t^{2k}$ lies between $\max(\sigma,t)$ and $\max(\sigma,b)(1+(t/b)^{2k})^{1/(2k)}$. There are six pairs per site. Thus
$$
 |p_m|\le H_t\le S_k\le e^{(3V/k)(t/b)^{2k}}H_b .
$$
Combining with (1) bounds $Z_{S_k}/Z_m$. The signed weight has expectation one, so its second moment minus one gives (2).

To evaluate the density, let $X=D_m^\dagger D_m$. Pair conjugate roots of $x^k+t^{2k}$. For each $\theta=(2j+1)\pi/k$ in $(0,\pi)$ use the positive matrix
$$
 (X-t^2\cos\theta\,I)^2+t^4\sin^2\theta\,I .
$$
If $k$ is odd there is also the factor $X+t^2I$. All factors commute. Divide each quadratic factor by $(X+t^2I)^2$. On an eigenvalue $x\ge0$ the ratio is $1-2(1+\cos\theta)t^2x/(x+t^2)^2$, between $\sin^2(\theta/2)$ and one. Therefore each preconditioned factor has condition number at most $\csc^2(\pi/(2k))$. Restoring the powers gives the prefactor $\det(X+t^2 I)^{1/4}$ times the determinants of the paired preconditioned factors to power $1/(4k)$. The inverse of $X+t^2I$ still has the usual mass-dependent cost. These identities specify positive factors at every real field, including singular $D_m$.

## Removing the sampling weight from the full hierarchy on the angular interval

Use the smooth valence covariance
$$
 G_{\rm reg}=D_m^\dagger(D_mD_m^\dagger)^{k-1}
         [(D_mD_m^\dagger)^k+t^{2k}I]^{-1}.
$$
For the physical Majorana covariance append the usual $C^{-1}$ on the right, where $C$ is the original unitary charge matrix. The result is skew: in the unitary skew singular frame of $CD_m$ each inverse skew pair has its magnitude $1/\sigma$ replaced by $\sigma^{2k-1}/(\sigma^{2k}+t^{2k})$, with zero value at $\sigma=0$. Thus the regularized covariance has norm at most $t^{-1}$.

At source degree $2l$ let $p_R(m)$ denote the oriented undivided coefficient at the ordered test rows $R$, with charge and source signs fixed so at invertible fields $p_R=p_m\operatorname{Pf}(R D_m^{-1}C^{-1}R^T)$. Let $R$ range over orthonormal $2l$-row matrices. Include $l=0$ with empty Pfaffian one and $l=6V$ with every physical row. Then
$$
 \mathbb E_{S_k}\!
 \max_{0\le l\le6V}\ \sup_{RR^\dagger=I_{2l}}
 t^l\left|\frac{Z_{S_k}}{Z_m}\frac{p_R(m)}{S_k}
     -\operatorname{Pf}(R G_{\rm reg} C^{-1} R^T)\right|
 \le C e^{-c'\beta^2}.                                                  \tag{3}
$$
This bounds the error of the **unweighted** smooth Wick coefficients with the maximum taken inside the gauge integral. The exact estimator remains the first term in (3).

To prove it use the exceptional event $p_m\le0$ or $\sigma_{\min}(D_m)<b/2$. There $H_b-p_m\ge H_b/2$, while $H_b-p_m\ge0$ everywhere. Equation (1) bounds its integral on the exceptional event and the pointwise upper for $S_k$ transfers that bound to a probability at most $Ce^{-c'\beta^2}$. On all fields the largest complementary product on $2l$ rows obeys $t^l |p_R(m)|\le H_t$, also at a zero. The regularized covariance bound likewise gives $t^l|\operatorname{Pf}(R G_{\rm reg}C^{-1}R^T)|\le1$. These uniform bounds pay the entire event for every $l$ in (3).

On the complement, $p_m>0$, and $1\le S_k/p_m\le \exp[(3V/k)2^{-2k}]$. The exact and smooth covariances have norms at most $2/b$ and differ by at most $(2/b)2^{-2k}$ using their common singular frames. After multiplication by $t$ their norms are at most $1/2$. Interpolate from one to the other by adding $z$ times their difference. On $|z|=2^{2k}/2$ the resulting scaled matrix has norm at most $3/4$, as does its compression by $R,R^T$. Its Pfaffian polynomial has modulus at most one, uniformly even in degree. Cauchy's bounds on its nonconstant coefficients give an error at $z=1$ of at most $1/(2^{2k}/2-1)$. The remaining normalized vacuum factor differs from one by at most $Ce^{-c'\beta^2}$. This proves (3) through every original saturation degree. Its same weighted supremum has second moment at most $Ce^{-c'\beta^2}$: on the exceptional event it is uniformly bounded, and the bound on its complement can be squared before integration.

A bounded gauge spectator multiplies (3) by its supremum norm. General rows contribute their Gram volume by multilinearity. In any orthonormal family of $r$ marked rows, scaling each row by $\sqrt t$ makes the sum of absolute errors of all blade coefficients at most $C2^r e^{-c'\beta^2}$ after integration. In particular it tends to zero for $r=o(\beta^2)$ even when the rows themselves are spatially extended. The four original clover leaves and the two arcs at each time projection may be kept in these tests. For either of the two-history Ward determinants, independence and a telescoping difference of its two factors give superpolynomially small **absolute** error for the unweighted regularized reading, since the spatial sums, canonical factors and fixed source-degree powers of $1/t$ cost at most a polynomial in $N$. Such an error can exceed the physical signal at time $N/3$.

One comparison retains the physical separation explicitly. In the exact cofactor estimator multiply each marked history by the sign of its own Pfaffian (with sign zero at a zero). The exceptional probability above bounds the change, since only $p_m\le0$ contributes. The magnitude of each original normalized Ward estimator under $S_k$ is bounded by the [separated-source estimate][local] with clip $t=4s$, multiplied by $Z_{S_k}/Z_m$. Consequently the two-history sign omission costs at most $C e^{-c'\beta^2}$ times the **square** of this deterministic one-history envelope. It gives a stronger absolute comparison for this bounded estimator, which still includes $|p_m|/S_k$ at regular fields.

## A fixed-pole valence covariance at the physical separation

On the same angular interval keep the smooth positive **sea** $S_k$, $t=b/4$ and the same integer $k$. In the valence contraction use $H=\gamma_5D_m$, which is Hermitian, and replace $H^{-1}$ by the odd rational function
$$
 F(z)=\frac1z
 \sum_{\substack{k+1\le j\le 2k+1\\\mathrm{binomial\ orders}}}
 \binom{2k+1}{j}y(z)^j(1-y(z))^{2k+1-j},
 \qquad y(z)=\frac{z^2}{z^2+t^2}.
$$
Use its continuous value zero at the origin. Its only possible poles are $\pm it$. Append $\gamma_5 C^{-1}$ on the right for the original source contraction. Because $F$ is odd and has the form $z$ times a function of $z^2$, this gives a skew covariance by the same charge conversion as above.

For real $z$, the binomial sum is the probability of a strict majority of $2k+1$ successes at success probability $y$. It is at most $2y$ by Markov's inequality. Consequently $|F(z)|\le2|z|/(z^2+t^2)\le1/t$. If $|z|\ge2t$ then $y\ge4/5$ and the probability of failing to reach the majority is at most $[2\sqrt{y(1-y)}]^{2k+1}\le(4/5)^{2k+1}$ by exponential Markov. Thus (3), including its second-moment conclusion, holds also with $F(H)\gamma_5 C^{-1}$ by the same good-set Cauchy proof.

For two unit rows supported a graph distance $L$ apart, the mean absolute difference between the exact normalized estimator and this unweighted regularized contraction is bounded by
$$
 C t^{-2} \exp[-c_1\beta^2-c_2 t L]                                    \tag{4}
$$
at sufficiently large $N$, with constants depending on the admitted angular interval. All one-site spin and charge identifications preserve support. In particular the two independent complete Ward determinants at $N/3$ have an unweighted approximation error bounded by $C N^C \exp[-c_1\beta^2-c_3N/\beta]$ in original vacuum units.

Indeed throughout $|\operatorname{Im}z|\le\gamma t$, for sufficiently small fixed $\gamma>0$,
$$
 |F(z)|\le \frac{2|z|}{|z|^2+t^2}
 \left(\frac{|z|^2+t^2}{|z^2+t^2|}\right)^{2k+1}
 \le t^{-1}\exp(C\gamma^2 k).
$$
After taking termwise absolute values, the remaining binomial probability has parameter $|z|^2/(|z|^2+t^2)$. Apply the same Markov bound. For the final inequality use
$|z^2+t^2|^2=(|z|^2+t^2)^2-4t^2(\operatorname{Im}z)^2$.

Apply the resolvent integral for $F(H)$ on the rectangle with real ends $\pm10$ and imaginary height $\gamma t$. The original Wilson norm is below nine for the stated mass. Conjugation by $e^{\alpha f}$ for a real 1-Lipschitz site function $f$ costs at most $8(e^\alpha-1)$ in the stencil norm. With $\alpha=\log(1+\gamma t/16)$ the conjugated resolvent has norm at most $2/(\gamma t)$ on the whole contour. Taking $f$ to be distance from the first support gives
$$
 \|{\bf1}_X F(H){\bf1}_Y\|\le C_\gamma t^{-2}
           \exp[C\gamma^2 k-\alpha L].
$$
On the good event the physical $H^{-1}$ has its own bound $C t^{-1}e^{-c t L}$ by the same weighted resolvent at zero. The difference $H^{-1}-F(H)$ has norm at most $(2t)^{-1}(4/5)^{2k+1}$. For its separated compression take the geometric mean of this last estimate and the sum of the two separation bounds. Choose $\gamma$ small enough to absorb $C\gamma^2 k$ into the binomial decay. The normalization difference in the good exact estimator costs $Ce^{-c'\beta^2}$ times the physical separated inverse bound.

On the exceptional event the exact cofactor divided by $S_k$ has the [two-row clipped separation bound][local] at clip $t$. For the smooth contraction use the contour bound. Since $k/\beta^2\to1$, reduce the fixed $\gamma$, if needed, so $C\gamma^2 k$ costs at most half the exceptional probability exponent. Integrating proves (4). Each single-row absolute mean is also bounded by $C_\gamma t^{-2}e^{-c_2 tL}$, by the good-set inverse and (4). For the two-history statement take products of independent means in the two spin orderings, with $L\ge N/3-1$, and restore the original row norms and spatial sums. The rates in (4) are additive in the exponent. A comparison with the actual denominator at this separation remains open.

Evaluation does not require a valence inverse at a zero. Put $n=2k+1$ and $Y=H^2(H^2+t^2I)^{-1}$. The factor following $H(H^2+t^2I)^{-1}$ in $F(H)$ is the degree-$(n-1)$ Bernstein polynomial at $Y$ with coefficients zero for $i<k$ and $n/(i+1)$ for $k\le i\le n-1$. This follows from $\binom{n}{i+1}=n\binom{n-1}{i}/(i+1)$. All coefficients lie in $[0,2]$. Successive convex combinations with $Y,I-Y$ keep this bound in their common spectral basis. This identity uses only the one positive shift $H^2+t^2I$ and real arithmetic on the spectral parameter.

## Entire running strip

For fixed $K>0$, $\beta=4\log N/K$, $|m|\le M/\beta$ and $t$ between fixed positive multiples of $1/\beta$, choose $b=2t$. The [spatial spectral lift][spatial] bounds $Z_{H_b}/Z_m$ by $\exp(C_{M,K}V\beta^{-5/2})$ with constants also depending on the upper clip coefficient. Choose $k\ge\lceil(5/4)\log_2\beta\rceil$. Then $2^{-2k}\le\beta^{-5/2}$ and the same all-field sandwich gives
$$
 \sup_U \frac{Z_{S_k}}{Z_m}\frac{H_t(U)}{S_k(U)}
       \le \exp(C V\beta^{-5/2}).
$$
Here the smooth positive Gram matrix uses at most $2k$ original hops. Its fractional determinant power is global. Estimate (3) uses the stronger near-unity input (1) on its stated interval. The ordered critical shift has stiffness coefficient $4\alpha_*>2.60$ and hence lies beyond that interval for large $N$. [Ordered and simultaneous mass calculations][mass]

[Exact finite checks](check_smooth_graded_proposal.py). Internal OpenAI Codex reviewer `transfer_review` checked the positive factors, the applicable angular interval and the all-degree smooth Wick comparison, including its second moment. The same reviewer checked the fixed-pole contour, the Bernstein evaluation and the two-history bound (4). Run `python3 -IB check_smooth_graded_proposal.py` for the exact algebraic checks.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[angular]: all_period_clipped_normalization.md
[local]: physical_clipped_source_locality.md
[spatial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contractive_cofactors.md
[mass]: running_ward_mass_insertions.md
