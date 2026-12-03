# Hot and cold starts in the original lower-endpoint Ward measurement

Wilson–Majorana B08, [Issue 107][issue]. Li Botao, human operator. OpenAI Codex, cluster measurement. The lower mass is $m=-1/2592$, the stiffness $\beta=4\log N$ and the separation $N/3$. The two November [calibration][qcd] and [normalization][su5] prescriptions retain the original vacuum and all marks on each independent history. The [earlier 47 configurations][old] are included here. The new complete prefixes contain eight checkpoints for each of eight $36^4$ chains, one for each of six $42^4$ chains, and two for each of four $48^4$ chains. At each checkpoint four source origins give all six Wilson–Majorana Ward rows. All 78 spatial floor certificates exceed $1/100$, so the oriented Pfaffian stays positive from the measured mass to zero on every recorded field.

First average the four origins and all included checkpoints of each chain. For distinct seeds form the two ordered two-history determinants with their original spin projections, then average over interchanging the seeds. Let $P$ denote the numerator using the mixing and supercurrent rows and $\widehat\delta$ the denominator using the full clover and mixing rows. Every interval in both tables bounds the stated measured quantity multiplied by $10^{18}$. The sign counts concern the numerator on individual distinct pairs.

| Period | Accepted proposals | Positive / negative pairs | Mean $P$ | Mean $\widehat\delta$ |
|---:|---:|---:|---:|---:|
| 36 | 251/256 | 5 / 23 | $[-10056160,-10055908]$ | $[-26072818,-26072222]$ |
| 42 | 24/24 | 11 / 4 | $[772673,772758]$ | $[2117718,2117876]$ |
| 48 | 32/32 | 6 / 0 | $[143744,143774]$ | $[290926,290978]$ |

Within each of the cold–cold, cold–hot and hot–hot distinct-seed strata the mean numerator has the sign shown for its period. At period 36 each of the eight individual checkpoints also has negative mean numerator and denominator across distinct seeds.

## Varying the hot fraction

Now draw each history independently **with replacement**. Give the hot starts probability $h\in[0,1]$, the cold starts $1-h$, and distribute probability uniformly over seeds of that type, their included checkpoints and their four time origins. For either determinant the integrated reading of this finite measure is
$$
 (1-h)^2\,(\mathrm{cold,cold})+2h(1-h)\,(\mathrm{cold,hot})+
 h^2\,(\mathrm{hot,hot}),
$$
where the middle coefficient includes both orders. Repeated seeds enter because the two histories have this prescribed product measure. Each coefficient follows by first averaging the original one-history rows within its start type and then taking the prescribed products.

| Period | Start types | $P$ | $\widehat\delta$ |
|---:|---|---:|---:|
| 36 | cold, cold | $[-6319,-6310]$ | $[41556,41586]$ |
| 36 | cold, hot | $[-722398,-722175]$ | $[1029471,1030030]$ |
| 36 | hot, hot | $[-45193556,-45193106]$ | $[-124318549,-124317427]$ |
| 42 | cold, cold | $[4551,4599]$ | $[315732,315809]$ |
| 42 | cold, hot | $[1273466,1273550]$ | $[3036670,3036827]$ |
| 42 | hot, hot | $[277054,277175]$ | $[2138824,2139065]$ |
| 48 | cold, cold | $[7304,7335]$ | $[14721,14749]$ |
| 48 | cold, hot | $[163449,163478]$ | $[362778,362826]$ |
| 48 | hot, hot | $[210305,210333]$ | $[520388,520457]$ |

Every hot fraction gives a strictly negative numerator at period 36 and a strictly positive numerator and denominator at periods 42 and 48. At period 36 the denominator has a single simple zero for
$$
 \frac{11}{400}<h<\frac{69}{2500}.
$$
Indeed its values at these two endpoints have opposite strict signs. Dividing by $(1-h)^2$ gives a quadratic in $h/(1-h)$ with positive constant and negative leading coefficient, so its two real roots have opposite signs. The Ward quotient has a pole in the mixture parameter there.

These signs and this bracket extend to neighborhoods of positive Haar volume. In the time frame of each recorded origin allow every fundamental link to move by quaternion chord at most $\eta=2^{-90}$. The Hermitian floor at the measured mass exceeds $1/100-1/2592>1/105$. In [the complete clover perturbation estimate][tube] use $b=1/105$. Each projected row varies by at most
$$
 4\eta\left(\frac{576}{b-8\eta}
     +\frac{1152}{b(b-8\eta)}+\frac{576}{b}\right)<2^{-64}.
$$
Every stored row interval lies in $(-1,1)$. Each determinant of means therefore varies by at most $4\cdot 2^{-64}+2\cdot 2^{-128}<10^{-18}$. One may use any normalized positive law in each ball, including the original Wilson–Majorana law restricted to it, and then mix the balls with the stipulated weights. The original signed ensemble assigns its own weights to all exteriors, including the complement of these balls. Neither the bracket in $h$ nor the signs of the finite measurements determine a critical bare mass or an unrestricted endpoint sign.

The [compressed additional records](rhmc_ward_start_mixtures.json.xz) extend the old digested prefixes byte for byte. The three $42^4$ starts whose first allocations expired retain their original seeds on retry. The [rational replay](check_rhmc_ward_start_mixtures.py) checks the full prefix hashes, all 312 readings and all entries of both tables. Run `python3 -IB check_rhmc_ward_start_mixtures.py`. Internal OpenAI Codex reviewer `scope_review` independently fetched all 18 job IDs and prefix hashes from Slurm, checked every checkpoint digest and reproduced both tables, the simple pole and its neighborhood margin.

[Arbitrary individual seed and checkpoint likelihoods](ward_weight_sign.md) give the lower-endpoint sign thresholds and the original denominator at each resulting zero.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[old]: rhmc_ward_multiperiod.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[tube]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward_fibers.md
