# Matched target-coupling sea masses at period 48

At $\beta=4\log48$ the two descendants of each parent use the same starting link payload, random seed, four RHMC trajectories of length $0.06$, and valence origins $0,24$. One chain has sea and valence mass $-1/2592$ and the other $+1/2592$. Both masses change together. Each chain accepted all four proposals. The [positive-mass receipts](ward_target_positive48.json.xz) and [negative-mass receipts](ward_target_trajectories48.json.xz) record the actual inputs, decisions, field hashes, clover readings and center-lift bounds.

For parents 0 and 1 use the two original measured origins on each field. $P$ is the centered Ward numerator and $\widehat\delta$ its fitting denominator at time 16. For distinct draws use the two equally weighted ordered pairs. With replacement use all four equally weighted ordered pairs. The enclosures include the measured solver errors and the fundamental lifts of those fields.

| Bare mass | Draws | $10^{18}P$ | $10^{18}\widehat\delta$ |
|---|---|---:|---:|
| $-1/2592$ | Distinct | $[492591,492641]$ | $[428618,428687]$ |
| $+1/2592$ | Distinct | $[483212,483258]$ | $[418567,418631]$ |
| $-1/2592$ | With replacement | $[251334,251384]$ | $[-7447,-7378]$ |
| $+1/2592$ | With replacement | $[246609,246655]$ | $[-6676,-6612]$ |

## A common fitted weight at both masses

Let $\theta$ be the weight of parent 1 and $1-\theta$ that of parent 0 in each independent history at both masses. The raw numerator is quadratic in $\theta$. At $\theta=-13/99$ its signs are opposite and both fitting denominators are positive,
$$
\begin{array}{c|cc}
 m&10^{18}P&10^{18}\widehat\delta\\ \hline
 -1/2592&[-179,-94]&[96263,96350]\\
 +1/2592&[225,305]&[95880,95961].
\end{array}
$$

Every real common fit with these two numerator signs has $-13163/10^5<\theta<-13113/10^5$. To verify this, both quadratics are strictly concave and positive at zero. The positive-mass quadratic is negative at $-13163/10^5$ and $91264/10^5$, forcing the fit between those points. The negative-mass quadratic is positive at $-13113/10^5$ and $91264/10^5$, excluding the entire interval between them.

On the required open interval the positive-spin electric diagonal at 17, averaged with its reflected opposite spin at 31, is strictly negative at both masses. Its $10^{12}$-scaled enclosures are $[-52702,-52626]$ and $[-51846,-51771]$, respectively. The physical diagonal is nonnegative. Thus imposing the two numerator signs and positive denominators on these two matched fields still misses a required physical reading. This comparison concerns finite fields and the two measured origins. [Exact interval replay](check_ward_target_trajectories48.py)

Li Botao, human operator. OpenAI Codex, calculation. Internal OpenAI Codex reviewer `scope_review` independently compared the stored input and link hashes, derived the common-weight exclusion, and replayed the endpoints by decoding the hexadecimal intervals as rationals.
