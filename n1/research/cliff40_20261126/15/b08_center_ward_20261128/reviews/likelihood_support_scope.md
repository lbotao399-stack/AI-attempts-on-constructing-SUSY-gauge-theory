# Independent review of origin likelihoods at period 45

Issue #149, Wilson–Majorana B08.3, PR #207. OpenAI Codex AI review on 30 November 2026. Input research revision `dd62c4f6e416bdbe684e367fa32dfad441aede8e`. I replayed the hot 48-sweep field at seed 30004501 with separation 15, the original antiperiodic gluino, and two independent draws. Write $P=s_2\tau_1-s_1\tau_2$ and $\widehat\delta=c_1\tau_2-c_2\tau_1$ in the [source row convention](../physical_period/likelihood_support.md). The one-history vacuum normalization is $Z$.

## Two likelihoods and one common likelihood

At $m=\pm3/(25\log45)$ I obtained the following bounds. The lower entry guarantees the indicated positive sign for every allowed likelihood. The upper entry admits a strictly negative example. The two histories in the common column draw independently using the same 45 weights. Each normalization divides by a positive number.

| Mass sign | Quantity | Independent $1000R$ | Common $1000R$ | High-weight mask for common negative example |
|---|---|---|---|---|
| $-$ | $P$ | $(1069,1070)$ | $(1070,1071)$ | `0x1cfc023db23d` |
| $-$ | $-\widehat\delta$ | $(1298,1299)$ | $(1319,1320)$ | `0x303ffc008e0` |
| $+$ | $P$ | $(1091,1092)$ | $(1092,1094)$ | `0x1cfc023fb63c` |
| $+$ | $-\widehat\delta$ | $(1260,1261)$ | $(1278,1279)$ | `0x303ffc008c0` |

Independently of the convex-hull implementation, I outward-rounded the enlarged row intervals on the $2^{-80}$ grid. In the second history I sorted the two perpendicular rays of each nonzero midpoint vector by integer cross products. In each intervening sector I maximized the scalar projection by assigning the high weight at positive projection and the low weight elsewhere. This enumerates all vertices of the second polygon. For each such vertex $(u,v)$, the first-history summand with midpoint $(x,y)$ attains its minimum at the high weight exactly when $yu-xv<0$. The coordinate error box of each history uses the high weight times the sum of its midpoint errors. Expanding both products encloses the perturbation by four linear and two quadratic terms. The four independent lower bounds remained strictly positive. At the four independent upper bounds I substituted the [replay's two masks](../physical_period/replay_likelihood_support.py) directly in the original row intervals and obtained strictly negative upper endpoints.

For the common likelihood the derivative with respect to origin $i$ adds the ordered $(i,j)$ and $(j,i)$ terms, including twice the $(i,i)$ term, multiplied by weight $j$ and summed over origins. I fixed one coordinate at a time in descending origin order whenever this derivative interval excluded zero on the remaining box. This fixed all 45 coordinates in each of the eight common-likelihood checks. Direct interval determinants give positive lower bounds and negative upper bounds at the respective table entries. By continuity and nesting of the boxes the first zero lies strictly between the two entries. Realization under a prescribed coarse observation requires its actual likelihood.

## Fixed bias and the bare-mass derivative

The positive restricted vacuum is first normalized on the gauge- and spatial-translation-saturated open tube of fundamental-link chord radius $2^{-70}$ around the **time-oriented** seed. Take translates of this same law, with origin 43 having probability $109/2925$ and every other origin having probability $64/2925$. A translated integration measure gives identical partition functions, so these coefficients stay fixed as $m$ varies. Equivalently one can choose an origin relative to the oriented seed and translate the readout. A mark independent of an already time-translation-invariant unmarked law gives equal expectations at every marked time. Differently weighted component laws normalized together can instead produce mass-dependent origin probabilities and additional derivative terms.

The [origin-zero archive](../physical_period/wide_mass_curves.xz) and [remaining origins](../physical_period/ward_running_hot_curve.xz) supply 45 distinct centers, four measured sink records per origin, and the same archived massless floor $2134646849745715/36028797018963968>1/20$. Their field identification uses the generation and translation records. The archives omit a raw link-buffer digest. The [tube estimate](../physical_period/wide_mass_root.md) includes the positive Pfaffian and its normalized covariance. For $u=2592m$, its row and derivative radii are bounded by $2^{-43}$ and $2^{-39}$ respectively, since $(1/2592)/(9/256)<1$.

Using `python3 -B physical_period/replay_likelihood_support.py` from the packet directory reproduced

$$
\begin{aligned}
10^{23}(P/Z^2)(0)&\in[-616019,-38960],&
10^{23}(P/Z^2)(1/20000)&\in[44827,621511],\\
10^{18}\widehat\delta/Z^2&\in[-261712,-254476],&
10^{15}\partial_m(P/Z^2)&\in[91,174]
\end{aligned}
$$

on the whole cap $|m|\le1/2592$ for the last line. The unique zero of $P/\widehat\delta$ in this cap is simple and lies in $(0,1/20000)$. Both running endpoint masses in the table have magnitude larger than $1/2592$.

I separately evaluated each of the 45 polynomials at radius $1/2592$, then applied its origin probability. Divide $[-1,1]$ into eight closed $u$-cells of length $1/4$. In each cell start with the interval power $[1,1]$ and repeatedly multiply by the cell. For the value use each archived degree-$j$ coefficient times the $j$th power. For the $u$ derivative use $j$ times that coefficient times the $(j-1)$st power for $j\ge1$. Enlarge each of the six rows by its own residual and tube error before averaging. Differentiate both normalized determinants by the product rule. For the quotient, divide the difference of the cross products of normalized derivative and value by the squared normalized denominator, then multiply by $2592$. The union of the eight rational enclosures gives

$$
-261871<10^{18}\widehat\delta/Z^2<-254338,\qquad
111<10^{15}\partial_m(P/Z^2)<153,\qquad
-659<10^3\partial_m(P/\widehat\delta)<-370.
$$

## First common likelihood giving a zero anywhere in the narrow cap

I placed the six open-tube row enclosures for each origin on the $2^{-100}$ grid by outward rounding, using increasing interval powers of $u$ as above. Take the low weight to be $100000$ and allow its common high endpoint to vary continuously over $[107988,107991]$. For the numerator derivative test with respect to each unfixed weight, every unfixed coordinate starts in $[100000,107991]$. A positive derivative fixes the low endpoint. A negative derivative fixes the high endpoint, whose interval remains $[107988,107991]$ in subsequent tests. Sweeping in descending origin order resolved all 45 coordinates on the whole mass cap. The unique minimizing mask of the **unnormalized** quadratic is `0x1cfc023db63d` for every high endpoint in this interval. Division by the square of the positive sum of weights preserves its sign.

For this mask, summing the normalized weighted rows and their derivatives on the eight mass cells gives $10^{18}\partial_m(P/Z^2)>105018$ simultaneously for every high endpoint in that interval. Independently, allow each of the 45 weights to range in $[100000,107991]$. For each raw coordinate sum, enclose $100000$ times the sum of the origin rows plus the sum of their products with $[0,7991]$. Substitution in $c_2\tau_1-c_1\tau_2$ gives a strictly positive lower bound. Division of that lower bound by $(45\cdot107991)^2$ gives $10^{18}(-\widehat\delta/Z^2)>115105$ throughout the cap for all these common weights.

For this mask the normalized numerator attains its minimum over mass at the left endpoint $m=-1/2592$. At fixed mass, each unnormalized coordinate is affine in the high weight, with slope equal to the sum over the marked origins. Differentiating the two products using these slopes gives a strictly negative upper bound for the unnormalized numerator derivative with respect to the high weight at the left endpoint throughout $[107988,107991]$. Explicit substitution there gives

| $R$ | Interval for $10^{24}P/Z^2$ at $m=-1/2592$ |
|---|---|
| $107988/100000$ | $[1668494,7209428]$ |
| $10798849/10^7$ | $[17226,5558154]$ |
| $10799014/10^7$ | $[-5543078,-2169]$ |
| $107991/100000$ | $[-8441122,-2900223]$ |

Hence, for each fixed admissible oriented-tube law, the first common likelihood ratio producing a quotient zero anywhere in the closed cap lies strictly in $(10798849,10799014)/10^7$. At this threshold the mask above gives a simple zero at $m=-1/2592$. For all smaller ratios the numerator is positive throughout the cap, by nesting the weight boxes. At $R=107991/100000$ the same mask has $10^{24}(P/Z^2)(0)\in[40044315,45557271]$, so its unique root lies strictly between $-1/2592$ and zero. The mass derivative and root here hold with the likelihood fixed as the mass varies. [Cap replay](../physical_period/replay_likelihood_support.py)

## October push

For the positive and negative parts $F_+=\max(F,0)$ and $F_-=\max(-F,0)$ of the integrable source, October's push $T$ has $TF=TF_+-TF_-$. The exact loss of the unnormalized scalar upper support at one coarse output is $(R-1)\min(TF_+,TF_-)$ for $R\ge1$. The pointwise maximizer assigns $R$ to $F>0$ and one elsewhere. Dividing by a likelihood-dependent vacuum or forming the two-history determinant requires its own analysis.

I compiled the [Lean source](../OctoberLikelihoodSupport.lean) independently against both recovered October trees using Lean 4.32.0. Each output had SHA-256 `d2b1c7648818815fdd4997a0de9a79aec9a32a1e8de53e24857f743581e04dec`. Both theorems reported only `propext`, `Classical.choice` and `Quot.sound`. The rational replay source SHA-256 with the cap-threshold calculation was `ecc265c0ff9939635a347c34f54ab74b3704ffa31c008f993d9f1c2cb7f228b7`. The unrestricted signed integral and cutoff-uniform Ward estimates remain open. [Lean receipt](../likelihood_support_receipt.json)
