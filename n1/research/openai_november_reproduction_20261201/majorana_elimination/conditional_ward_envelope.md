# Conditional absolute moments of the original two-history Ward source

Wilson–Majorana B08, [Issue 107][issue]. Li Botao, human operator. OpenAI Codex, calculation and replay. Input [375d616][input]. On the measured $36^4$ and $45^4$ orbit neighborhoods, integration over the two independent source times reduces the absolute moment of **either replica-symmetrized undivided Ward product** by the factors in (2). At $45^4$ both running masses also admit a strict further decrease by integrating one uniformly selected fine link after the full orbit average. The decrease in the unnormalized integral exceeds $2^{-70000N^4}N^{-96N^4}$ at each certified period for its indicated kernel. The physical endpoint sign remains open.

The November reference uses the integrated norm $\mathrm{Stated}(X)=\int\|X(U)\|\,d\mathrm{prior}(U)$ in its source-testing inequality. When the test is measurable on the retained variables, the signed conditional integral has exactly the same pairing with that test. The following calculations concern the scalar physical Ward marks at unit test. An observation depending on hidden variables must be included inside the conditional integral. [November definition and testing inequality][nov]

## Independent source times

The stored $c_i,\tau_i,s_i$ are the vacuum-divided real projections of the original mass, centered mixing-current and centered supercurrent rows, respectively. The labels $i=1,2$ select the original identity and temporal-gamma spin traces. Each history includes the spatially averaged clover probe, spatially summed sink, and antiperiodic fermion seam. On the positive-Pfaffian tubes let $p(U)$ be the original oriented vacuum of field $U$. For two histories $U,V$ the undivided ordered kernels are
$$
\begin{aligned}
P(U,V)&=p(U)p(V)[s_2(U)\tau_1(V)-s_1(U)\tau_2(V)],\\
\widehat\delta(U,V)&=p(U)p(V)[c_1(U)\tau_2(V)-c_2(U)\tau_1(V)] .
\end{aligned}
$$
Each extends everywhere by its original pair of Berezin cofactors. For either ordered kernel take $K(U,V)$ to be its mean with the reversed kernel, as in the [original absolute-moment estimate][abs]. Write $T_i U$ for time translation of the entire history by $i$, transporting the fermion seam. At fixed histories let $\langle\cdot\rangle$ denote the uniform average over $N^2$ independent pairs of shifts $(i,j)$, each in $\{0,\ldots,N-1\}$. For $X=K(T_iU,T_jV)$,
$$
 \langle|X|\rangle-|\langle X\rangle|
 =2\min\bigl(\langle\max(X,0)\rangle,\langle\max(-X,0)\rangle\bigr).                 \tag{1}
$$
Both sides contain the common $p(U)p(V)$ on a positive tube. Original Wilson and oriented vacuum weights are separately invariant under each shift. Integrating the signed orbit mean therefore recovers the original signed two-history mark.

Take the 48-sweep cold and hot orbit neighborhoods of chord radius $2^{-70}$ at $\beta=4\log N$, $m=\pm12/(25\beta)$, separation $N/3$. For **each** of the cold–cold, mixed and hot–hot pairs, the following are strict upper bounds on $|\langle X\rangle|/\langle|X|\rangle$ and strict lower bounds on (1) divided by $p(U)p(V)$. Both columns apply to either kernel.
$$
\begin{array}{c|r|c|r}
 N&\mathrm{sign}(m)&\text{upper ratio}&10^{18}\,\text{lower decrease}\\ \hline
36&-&103/500 &1209467\\
36&+&59/250 &461353\\
45&-&147/1000&102337\\
45&+&129/1000&33284
\end{array}                                                                     \tag{2}
$$

The archive identifies both starts by seed $30000000+100N+\mathbf1_{\rm hot}$ and 48 sweeps. Each of the six projected-row intervals is enlarged by $2^{-43}$ on its open tube using the published bound $2^{27}2^{-70}$. The replay rounds each endpoint out to a multiple of $10^{-23}$, forms both ordered products at each pair of times, and averages the forward and reverse before taking positive and negative parts. If $[l,u]$ encloses each symmetrized value, the numerator of the ratio is at most $\max(|\langle l\rangle|,|\langle u\rangle|)$ and the denominator at least $\langle\max(l,0)+\max(-u,0)\rangle$. Applying (1) to these same sign parts gives the lower decrease. Integrating the pointwise inequalities allows any original physical odds on these two neighborhoods. The [earlier orbit fluctuation bound][prior] treats the ordered kernels. [Original gauge and source perturbation constants][running]

For the unrestricted **unnormalized** two-history Wilson integral (1) is nonnegative at every pair, including the complement. Its integral is strictly positive. For example take both fields in the original cold product of caps, put $V_4=N^4$ and $\eta=2^{-70}$, and let $d$ denote the last entry in the applicable row of (2) times $10^{-18}$. The kinetic floor plus mass after the link perturbation exceeds $1/128$, giving $p(U)>(1/128)^{6V_4}$ from the $12V_4$ singular values. One field has Wilson price at most $12\beta V_4$ and its cap volume exceeds $(\eta^3/16)^{4V_4}$. Therefore the integral of (1) exceeds
$$
 d\,128^{-12V_4}e^{-24\beta V_4}(\eta^3/16)^{8V_4}.                              \tag{3}
$$
For the vacuum-normalized two-history result divide (3) by the squared physical partition function. The relative factors of (2) apply on the indicated tubes. The whole-ensemble bound (3) is additive. [Normalized Haar caps and Wilson price][caps]

## Continuous temporal bonds and one further integration

At $N=36,39$, $m=\pm1/2592$, fix the measured eight-sweep cold and hot exteriors. In the time-translated frame each history's temporal link at $N-2$, spatial site equal to its seed modulo $N^3$, ranges over all $SU(2)$. Other links can move simultaneously by chord $2^{-75}$. Use the archived twelve point-source residual bounds at each anchor. For the original compressed inverse $F D_m^{-1}E$, the Frobenius norm of its dyadic iterate plus the Euclidean norm of its twelve certified column errors bounds its operator norm $u$. The signed row change on the bond is
$$
 -L D_m^{-1} E(I+H F D_m^{-1} E)^{-1}H F D_m^{-1}b ,
 \qquad \|(I+H F D_m^{-1}E)^{-1}H\|\le 2/(1-2u).
$$
Here $E,F,H$ are the endpoint injection, opposite-end extraction and temporal-hop update, $b$ is the original probe and $L$ its signed sink. The replay computes the compressed source and sink norms separately in each spin, then adds the published remaining-link error. The resulting two orderings have the following outward intervals in units $10^{-18}p(U)p(V)$ on the mixed pair. [Original spin contractions and tube bounds][bond]

| $N$, time origin, kernel | Mass sign | Cold then hot | Hot then cold | Upper ratio after averaging the two orders |
|---|---:|---:|---:|---:|
| $36,0,P$ | $-$ | $(-49046,-45971)$ | $(45301,49327)$ | $1/20$ |
| $36,0,P$ | $+$ | $(-47909,-44925)$ | $(44267,48199)$ | $1/20$ |
| $39,13,\widehat\delta$ | $-$ | $(-562289,-557550)$ | $(1025710,1033838)$ | $1/3$ |
| $39,13,\widehat\delta$ | $+$ | $(-553597,-549232)$ | $(1007911,1015405)$ | $1/3$ |

For opposite signed values $a<0<b$ the ratio is $|a+b|/(b-a)$, maximized over the enclosing rectangle at a corner. Integrating the signed source over the two free bonds before taking its absolute value can only decrease the envelope further. Both orders must have the same normalization. Independent histories with the same law have equiprobable orders given the unordered pair. The hot-to-cold physical odds set the probability of a mixed pair.

There is strict cancellation even **after symmetrization**. At $36^4$, origin zero, either cap endpoint, $10^{18}K/[p(U)p(V)]>151600$ on the mixed determinant pair and $< -70360$ on the hot–hot pair. At $45^4$, either running endpoint, with all times already averaged, the analogous numerator is $<-32690$ on the mixed pair and $>15505$ on the hot–hot pair. These comparisons include independent within-tube variations for both histories.

## Integrating one original fine link

Use the symmetrized determinant at $N=36$, time origin zero, and the fully time-averaged symmetrized numerator at $N=45$, at their respective masses above. In this paragraph $K$ denotes that raw scalar kernel on two independent histories. Choose one of the $4V_4$ links of the first history uniformly and integrate it against the conditional pure Wilson law before taking the absolute value. With the original two-history unnormalized Wilson weight restored, the decrease in the integrated absolute moment is strictly greater than
$$
 2^{-70000V_4}N^{-96V_4}.                                                        \tag{4}
$$

**One-link inverse moment.** Any fixed one-link slice of the raw cofactor has the restriction of a polynomial of degree at most six in the four fundamental quaternion coordinates. The two clovers account for up to two degrees, and the two spin copies of adjoint minors account for at most four. Both symmetrization and translation averaging preserve this property. [Single-link degree proof][degree]

For a trigonometric polynomial $f$ of degree at most six, multiplication by $e^{6it}$ gives a polynomial in $e^{it}$ with at most twelve roots. For a root of modulus $r$, measure its angular displacement by $t$. The ratio of the distance from any evaluation point to that root to its distance from $e^{it}$ is at most $1/|\sin(t/2)|$, since
$$
 |e^{it}-r|^2-(1+r)^2\sin^2(t/2)=(1-r)^2\cos^2(t/2).
$$
Apply Hölder with exponent equal to the number of roots to each root factor in $|f(t_*)/f(t)|^{1/24}$. The resulting exponent for a single factor is at most $12/24=1/2$. Its circle mean is at most $2$ by $\sin(t/2)\ge t/\pi$ on $[0,\pi]$. Thus the normalized circle integral of $|f|^{-1/24}$ is at most $2|f(t_*)|^{-1/24}$ at every nonzero evaluation.

Write the unit quaternion as the two complex numbers $(e^{i\phi}\cos t,e^{i\psi}\sin t)$. Each angle gives a trigonometric polynomial of degree at most six. With all angles uniform on the circle, $\cos^2t$ has arcsine density. Normalized Haar instead gives that coordinate uniform density, so its density relative to the three-angle law is $(\pi/2)|\sin 2t|\le\pi/2$. Successive circle integration costs at most $2^3\pi/2<16$ on each link. Start at a point where $|K|$ attains its maximum. Successive integrals are finite by the one-circle inequality and Tonelli's theorem. For product probability Haar $H$ on all $8V_4$ links and $0<z<1$ this gives
$$
 H\{|K|\le z\|K\|_\infty\}\le 16^{8V_4}z^{1/24}.                                \tag{5}
$$

**Switching one link.** Under Haar draw one cold candidate, one hot candidate and a common partner independently, initially without restrictions. Require them respectively to enter the cold, hot and hot product balls of radius $2^{-75}$. This event has probability greater than $2^{-2748V_4}$ since each link cap has mass exceeding $2^{-229}$. The starting and ending kernels with that partner have opposite signs by the two mixed versus hot–hot certificates. Both local coercivity bounds exceed $1/1024$ on these smaller balls, and the smaller certified divided margin exceeds $2^{-46}$. Thus $\|K\|_\infty>2^{-120V_4-46}$.

Replace the $4V_4$ links of the first candidate successively by those of the second. Before imposing the event each of the $4V_4+1$ intermediate pairs has law $H$. Take $z=2^{-67000V_4}$ in (5). A union bound gives probability less than $2^{-2748V_4-1}$ that any intermediate pair lies in the small-value set. With probability greater than $2^{-2748V_4-1}$ some replacement therefore switches sign with both absolute values exceeding $z\|K\|_\infty$.

For one replacement, conditional on all other links, the two link values are independent Haar. If the positive and negative threshold portions have Haar probabilities $a,b$, the switch probability is $2ab$. The loss from integrating the true conditional Wilson law, with the outer Wilson mass restored, is twice the smaller weighted sign integral on that exterior, as in (1). It is at least $2e^{-24\beta V_4}z\|K\|_\infty\min(a,b)$ per unit exterior Haar. Since $\min(a,b)\ge ab$, summing over the possible switches and dividing by $4V_4$ gives the lower bound
$$
 e^{-24\beta V_4}\,\frac{2^{-69868V_4-47}}{4V_4}
 > N^{-96V_4}2^{-70000V_4}.
$$
The normalized Ward envelope uses this difference divided by the same squared physical vacuum. The numerical bound concerns the random choice of one link at these two periods. It leaves the sign and size of the signed endpoint margin open.

## An adjoint comparison and its residual

On the negative-mass family in the [regular crossing proof](negative_mass_zero_pair.md), let $K$ be either full-orbit symmetrized raw product. Its vacuum-divided reading is $K/[p(U)p(V)]$. On the eight selected fundamental links of the first history write $\sigma$ for the choices of center signs. The original adjoint matrix, both vacua, and their signs are constant on this orbit. Near the regular crossing the coefficient
$$
 2^{-8}\sum_{\substack{\sigma\in\{\pm1\}^8\\\text{center lifts}}}
       \left(\prod_{i=1}^{8}\sigma_i\right)K(\sigma U,V)
$$
is bounded away from zero in absolute value by continuity and the projected-residue calculation. Each of the 256 lifts has conditional probability at least $2^{-8}e^{-96\beta}$ under the absolute physical law. Indeed eight links meet at most 48 distinct plaquettes and the range of the action in units of $\beta$ is at most 96.

Let $H$ be any measurable comparison for the vacuum-divided reading whose coefficient of that same eight-sign product is zero almost everywhere on the orbits. This includes every function of both adjoint fields and any sum of terms each missing at least one of the eight selected signs. The largest absolute residual among the 256 lifts is bounded below by the absolute value of its eight-sign coefficient, which exceeds $c/|p(U)p(V)|$ on the crossing chart. On this chart $p(U)$ is a real transverse coordinate, $p(V)$ stays positive and bounded, and the Haar Jacobian and Wilson density are strictly positive. Averaging over the lifts and integrating $|p(U)|$ over $0<\pm p(U)<c'/z$ gives, on each first-history Pfaffian sign,
$$
 \Pr_{\rm abs}\!left(
     \left|K/[p(U)p(V)]-H\right|>z,\ \pm p(U)>0
 \right)\ge c''/z^2
$$
for all sufficiently large $z$ at fixed $N,m,\beta$. The constants may depend on the chosen crossing. In particular subtracting the conditional expectation given all adjoint links leaves an infinite second moment. Integrating the undivided kernel before estimating its absolute moment, as in (1), is well-defined also at the crossing. The original signed expectation is still required for mass tuning. At the two independent crossings the same proof uses the product of all sixteen signs. Each assignment has conditional probability at least $2^{-16}e^{-192\beta}$. A comparison with vanishing sixteen-sign coefficient therefore leaves a lower tail $c\log(z)/z^2$ in every Pfaffian-sign quadrant, by the product integral in the crossing proof. A distinct OpenAI Codex scope reviewer checked the center-orbit probability and transverse integral.

The variance obstruction persists for any finite bank of $n\ge2$ independent draws from the absolute law. Take the ordered-pair average of the symmetrized vacuum-divided mark with its two Pfaffian signs restored. Its expectation times the squared absolute partition function is the undivided signed numerator or denominator. Put the first two histories at the double crossing and the other $n-2$ in a small positive-vacuum box. Denote the first two Pfaffians by $x,y$. On a fixed sign quadrant, multiply the bank average by $xy$. The term for that pair has a nonzero limit, up to the nonzero pair count and the fixed signs used for reweighting. Each term using just one of these two histories has a factor $x$ or $y$ left over, and all other terms have $xy$. The product therefore stays bounded away from zero in a smaller box. Independence then gives the same $c_n\log(z)/z^2$ lower tail, even in the quadrant where every vacuum in the bank is positive. This is an assertion about the numerator or denominator pair average before a fit. At the [running negative mass](negative_pfaffian_probability.md), any bank of at most $N^k$ draws, for fixed $k$, has probability at most $C N^k e^{-c\beta^2}$ of containing a negative vacuum on the cutoffs of the angular-forest bound. The positive-quadrant variance divergence and this upper probability bound hold simultaneously.

A bounded estimator for the signed rows can instead use the [existing positive raw-source envelope][bounded]. These results identify the divergence of the vacuum-divided residual and a strict decrease in the absolute raw integral under conditional averaging. Neither gives the sign of the resulting integral.

[Independent standard-library replay](check_conditional_ward_envelope.py)

```sh
python3 -I -B n1/research/openai_november_reproduction_20261201/majorana_elimination/check_conditional_ward_envelope.py
```

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/375d6163f41b28920b69e719b300b5aaa38eb3a5
[nov]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[abs]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/averaged_sign_parts.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/orbit_cancellation.md
[running]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/running_time_orbits.md
[caps]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/endpoint_parts.md
[bond]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward_fibers.md
[bounded]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/bounded_ward.md
[degree]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/fine_ward_cubature.md#L25-L28
