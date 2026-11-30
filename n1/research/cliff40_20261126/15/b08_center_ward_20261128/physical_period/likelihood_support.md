# How strongly can an observation change the period-45 Ward sign?

Issue #149, Wilson–Majorana B08.3. Li Botao / OpenAI Codex. Input `dd62c4f6e416bdbe684e367fa32dfad441aede8e`. Use the hot 48-sweep field, seed 30004501, the original antiperiodic gluino, and the two separately integrated histories at separation 15. The [complete time orbit](running_hot_orbit_mass.md) has positive numerator throughout $|m|\le9/256$.

## A regular zero inside the original mass cap

Start with its positive Wilson–Majorana law restricted to the gauge- and spatial-translation-saturated link-chord $2^{-70}$ neighborhood of the **oriented** seed. At each mass translate that law uniformly in fine time with probability $64/65$, and by the particular shift selecting measured time origin 43 with probability $1/65$. Each translated restriction has the same vacuum mass. The resulting restriction with multiplicities is a mass-independent weighting of the original measure. Make the two history draws independently from this same law. The weights of origin 43 and each other origin are $109/2925$ and $64/2925$, respectively. The construction retains the original spatially averaged probe and breaks fine time-translation invariance.

With $Z$ its one-history vacuum, $P=s_2\tau_1-s_1\tau_2$ and $\widehat\delta=c_1\tau_2-c_2\tau_1$ in raw row units, the full closed interval $|m|\le1/2592$ satisfies

$$
-261712<10^{18}\widehat\delta/Z^2<-254476,\qquad
91<10^{15}\partial_m(P/Z^2)<174 .
$$

At $m=0$, $-616019<10^{23}P/Z^2<-38960$. At $m=1/20000$, $44827<10^{23}P/Z^2<621511$. Hence the original quotient under this fixed weighting has exactly one zero in the mass cap. It is simple and lies in $(0,1/20000)$. The replay rescales each archived solve to radius $1/2592$ **before** bounding residuals. It averages the six one-history polynomials and their own remainders before forming products. Translation preserves each anchor vacuum derivative. The covariance in each individually normalized oriented tube is covered by the [open-tube derivative bound](../reviews/wide_mass_root_scope.md). The mixing probabilities are constant in mass. Biasing a lab-time label independently of an already time-invariant ensemble would leave its expectations invariant.

## Sharp thresholds for reweighting the time origins

At the two running masses $m=\pm12/(25\beta)$, $\beta=4\log45$, give each origin a likelihood in $[1,R]$, then normalize. The following brackets enclose the first $R$ at which the stated quantity can vanish. At the lower bound every allowed choice gives a strict positive sign. At the upper bound an explicit choice gives a strict negative sign. Continuity supplies a zero between the two. All bounds include the open-tube row error. The two masses here lie outside the narrow cap of the preceding calculation.

| Mass sign | Quantity | $1000R$, independent likelihoods | $1000R$, identical likelihood |
|---|---|---:|---:|
| $-$ | $P$ | $(1069,1070)$ | $(1070,1071)$ |
| $+$ | $P$ | $(1091,1092)$ | $(1092,1094)$ |
| $-$ | $-\widehat\delta$ | $(1298,1299)$ | $(1319,1320)$ |
| $+$ | $-\widehat\delta$ | $(1260,1261)$ | $(1278,1279)$ |

To verify the independent bounds, take at each origin the two spin readouts of the chosen first row and of the mixing row. With normalization denominators omitted, each possible mean ranges over the sum of the 45 segments joining the respective readout to $R$ times that readout. This convex polygon is constructed by taking the convex hull of the two endpoint translates of the previous polygon. A bilinear determinant attains its minimum on a pair of vertices. Each vertex retains the actual set of origins at the larger likelihood. Rounding the two components of an input vector to a midpoint with errors $e_x,e_y$ enlarges the final polygon by at most the rectangle with radii $R\sum e_x,R\sum e_y$, with sums over the 45 origins. The replay uses integer interval endpoints, bounds the determinant error before accepting either sign, and prints the witnessing masks.

For identical likelihoods the objective is quadratic. Differentiation with respect to one weight gives a linear form in all 45 weights, including its own weight. Whenever this derivative interval on the whole current box is strictly positive or negative, every minimum has that coordinate at its lower or upper endpoint respectively. At each tabulated bound this procedure fixes all coordinates. The replay then encloses the original ordered determinant at the resulting vertex. These thresholds concern assigned weights on oriented translates. Realizing a given witness by a particular October observation requires its actual likelihood.

## First common likelihood ratio admitting a zero anywhere in the mass cap

Let the same weights in $[1,R]$ apply at every mass and in both independent histories of the oriented tube. The least ratio allowing a regular zero somewhere in $|m|\le 1/2592$ lies strictly between
$$
      \frac{10798849}{10^7}< R_* < \frac{10799014}{10^7}.
$$
Thus the larger likelihood need exceed the smaller by less than $7.99014\%$. For a fixed base tube law, the first zero occurs at its negative mass endpoint. Across the entire cap, the same set of higher-weight origins minimizes the **unnormalized quadratic** at both displayed ratios. In zero-based origin indexing its bit mask is `0x1cfc023db63d`. The positive normalization by the square of the sum of weights preserves the signs and zeros.

To check the common minimizing mask over the whole cap, enclose each of the 45 curves on that single closed interval and fix the signs of the quadratic partial derivatives as above. Then combine the row coefficients at the minimizing weights *before* bounding the mass derivative on eight cells. In units of $10^{-24}$ the two numerator enclosures at $m=-1/2592$ are $(17226,5558154)$ at the lower ratio and $(-5543078,-2169)$ at the upper ratio. Their normalized numerator mass derivatives exceed $114057\cdot10^{-18}$ and $114189\cdot10^{-18}$ respectively throughout the cap. At $m=0$ the upper-ratio numerator exceeds $42915418\cdot10^{-24}$. At this same ratio the minimizing weighting thus gives a unique simple root in $(-1/2592,0)$ with $10^{18}\widehat\delta/Z^2<-260421$. Every permitted weighting at the lower ratio retains positive numerator throughout the cap.

The [independent interval calculation](../reviews/likelihood_support_scope.md) fixes the same minimizing mask for **all** intervening common ratios, proves its positive mass derivative there, and bounds the determinant away from zero for every common weighting in the whole searched range. At $m=-1/2592$ the unnormalized numerator of the minimizing mask decreases strictly with the upper weight, proving the first-contact statement. All these probability choices are on the measured family of translates; the physical probability on their exterior remains necessary for B08.

## Support of observations under the recovered October kernel

For an integrable real fine source $F$ (including its unnormalized density), write $F_+=\max(F,0)$ and $F_-=\max(-F,0)$. Any real linear combination of the two spin readouts can be used. At every outgoing gauge field the October push $T$ obeys

$$
 T[F+(R-1)F_+]-
 \big[TF+(R-1)(TF)_+\big]=(R-1)\min(TF_+,TF_-).
$$

Indeed $TF=TF_+-TF_-$, and the terms on the right are nonnegative for $R\ge1$. For any integrable scalar readout, the maximum of its integral after multiplying by a measurable likelihood in $[1,R]$ is its integral plus $R-1$ times the integral of its positive part. The bound is attained by giving the positive set weight $R$ and its complement weight one, using a measurable representative. Integrating the identity and using October's mass-preserving push therefore gives the **exact loss of maximal weighted response** when the likelihood can depend only on the coarse output. This holds on the unrestricted fine measure, at every finite cutoff, also for a signed fine cofactor. Repetition adds the losses from the successive steps. Determining the unrestricted physical signs still requires the actual integrated rows at the prescribed separation.

[Independent scientific review](../reviews/likelihood_support_scope.md) · [Lean proof](../OctoberLikelihoodSupport.lean) · [Two Lean builds](../likelihood_support_receipt.json) · [Rational interval replay](replay_likelihood_support.py)

The [independent compilation](../reviews/likelihood_support_scope.md) covers the two original declarations at commit `dd601aa`. The [expanded receipt](../likelihood_support_receipt.json) also covers measurable attainment and the integrated loss. Its clean and release builds both produced object SHA-256 `1ac52620e194c911b2fee1e4e4e019ac8b4a496d7cc9c3ef250a00295a2866ca`.
