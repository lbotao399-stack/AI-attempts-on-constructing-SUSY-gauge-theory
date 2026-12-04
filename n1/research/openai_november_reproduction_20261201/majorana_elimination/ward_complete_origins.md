# Thermal admissibility of the complete Ward time orbits

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). At $m=-1/2592$, $\beta=4\log N$, $t=N/3$, use the mass, mixing and supercurrent columns of the [three-reading transfer calculation](three_readings_negative_ward_signal.md). The two histories in each determinant are independent draws. The following weights describe finite field populations.

## Ordered matrices at four period-36 source times

At the four source times $0,9,18,27$ on each of the eight [complete period-36 backgrounds](rhmc_ward_continued_fields.md), resolve all four ordered electric and magnetic entries at $t-1,t,t+1$ in each spin. Here the field measurement averages only these four time origins. The [eight completed Slurm outputs](ward_thermal_planes36.json.xz) contain all 32 original and split-source solves. The [interval replay](check_ward_thermal_planes.py) matches the direct six readings to the previous field records and independently reconstructs them from the ordered entries.

Sum the reversed-spin [positive three-clock squares](positive_diagonal_ward_sign.md#a-three-clock-test-on-both-running-masses-and-both-stored-origins) with the following vectors and weights.
$$
\begin{array}{r|rrrr}
 \text{weight}&u_E&u_B&v_E&v_B\\\hline
 21&0&1&0&-1\\
 1&0&3&1&-3\\
 2&1&3&1&-3
\end{array}
$$
The three coefficient matrices at $t+1,t,t-1$ in electric–magnetic order are
$$
 \begin{pmatrix}2&6\\6&48\end{pmatrix},\qquad
 \begin{pmatrix}4&3\\3&-96\end{pmatrix},\qquad
 \begin{pmatrix}3&-9\\-9&48\end{pmatrix}.
$$
The sum of the absolute coefficients on the ordered real entries is $62+106+69=237$. After division by $237$ and averaging all Wilson-weighted fundamental lifts, the upper endpoints on fields $0,\ldots,7$ in units of $10^{-12}$ are
$$
 (-11669,-11431,-60157,-111375,-10446,-39834,-10803,-13307).
$$
For the lift error, each entry has two spin columns, sink and source norms at most six after the spatial normalization, and inverse norm at most 105. Twice the resulting bound times the [probability of a center defect](rhmc_ward_continued_fields.md#computations) bounds the change of the mean. The physical square is nonnegative for every temporal origin. Hence **every choice of the eight field weights** at these four origins misses a physical ordered entry by at least $10446/10^{12}$. The [six-coordinate calibration](ward_thermal_weight_floor.md) uses all 36 origins. Its positive projected moment representation does not supply the ordered matrices for the four-origin measurement.

For chain 3 at origin 27 the [nine-mass interpolation](ward_mass_planes.md) gives the signatures at all three clocks throughout the bare cap.

The [full ordered calculation at all 36 origins](ward_matrix_moments.md#complete-period-36-signed-mixtures) excludes every normalized signed weighting of these eight fields.

## Period 42

Give chain 3 probability $h$ and chain 0 probability $1-h$. At each field average over all 42 source origins and integrate all fundamental lifts with their Wilson weights. The four earlier origins and the two source-field digests come from the [matched-field archive](rhmc_ward_continued_fields.md). The [sixteen completed jobs](ward_complete_origins42.json.xz) supply the missing 38 origins on each field. The [exact replay](check_ward_complete_origins.py) checks both field hashes, all solver intervals, job identities and the center-error bounds.

For $P/Z_m^2$ and $\widehat\delta/Z_m^2$ the Bernstein weights are $(1-h)^2,2h(1-h),h^2$, with $Z_m$ the signed partition used in the original readings. In units of $10^{-18}$ the enclosed coefficients are
$$
\begin{array}{c|rrr}
 & (0,0)&(0,3)&(3,3)\\\hline
P/Z_m^2 &[4627,4636]&[211817,211879]&[-1917991,-1917879]\\
\widehat\delta/Z_m^2 &[31447,31462]&[564518,564658]&[-3717177,-3716915].
\end{array}
$$
Each polynomial in the odds $h/(1-h)$ has opposite constant and leading signs and one positive zero. Direct endpoint evaluation gives
$$
18785<10^5 h_P<18791,\qquad 24779<10^5 h_{\widehat\delta}<24785.
$$
At the first zero $10^{18}\widehat\delta/Z_m^2\in[61779,61879]$. Both mass spin norms are positive throughout the unit interval. The centered slopes exclude this zero from the physical midpoint moment set.

The [84 ordered-current readings](ward_ordered_planes42.json.xz) give a separate obstruction from transposition alone. Over all real $h$, the infimum of the maximum entry change needed to make all six real matrices symmetric lies in $[14143,14160]/10^{12}$. Throughout the displayed numerator-root interval the required change lies in $[34531,34560]/10^{12}$. These enclosures include the fundamental lifts. Four interrupted jobs supplied $4,4,5,5$ valid origins, and their four completed retries supplied $2,2,1,1$. The [replay](check_ward_ordered_orbits.py) matches every ordered reading to the direct solver intervals and the field digest at its origin.

Indeed, at fixed $h$ the distance is half the maximum absolute skew entry. Write $a_i,b_i$ for the two fields' electric–magnetic minus magnetic–electric entries at clock and spin $i$. All slopes $b_i-a_i$ exclude zero. The intervals $|a_i+h(b_i-a_i)|\le2d$ in $h$ share a point exactly when each pair intersects. Solving the pairwise inequalities gives the minimal $d$ as the maximum over distinct channels $i,j$ of
$$
 \frac{|a_i b_j-a_j b_i|}{2(|b_i-a_i|+|b_j-a_j|)} .
$$
The signed quotient is linear-fractional in any one endpoint with the others fixed, so its extrema over the certified endpoint box occur at vertices. A separate internal OpenAI Codex review minimized the affine upper and lower envelopes directly and recovered both enclosures.

In detail, $p_\pm=(c_2\pm c_1)/2$ are the spin norms and $\partial p_\pm$ their centered slopes. The [thermal slope inequality](three_readings_negative_ward_signal.md) implies
$$
 \partial p_-\le p_-\frac{(p_+/p_-)^{1/14}-(p_+/p_-)^{-1/14}}{2}.
$$
The function $(y^{1/14}-y^{-1/14})/2$ is strictly concave for $y>0$. At $y=x^{14}$ its derivative is $x^{-14}(x+1/x)/28$. Its tangent thus bounds the right side above by the linear form
$$
 x^{-14}\frac{x+1/x}{28}p_+
 +\left(\frac{x-1/x}{2}-\frac{x+1/x}{28}\right)p_- .
$$
With $x=10813/10000$ this form lies below $\partial p_-$ for every $10^5 h\ge12691$. At $h=0,12683/10^5$ the two strict thermal slope bounds hold on all 64 corners of each six-coordinate interval box. Convex mixing gives positive midpoint models throughout the interval between those two weights. The four-origin calculation gives $16049<10^5 h_P<16052$ and excludes all $10^5 h\ge13980$ by the tangent at $x=612/625$.

Widen each of the six complete coordinates by $10^{-8}$ independently. The first tangent still excludes $10^5h\ge16040$. Below this cut, bilinearity gives nonnegative Bernstein weights on the interval between zero and the cut. Bounding its three polarized coefficients gives
$$
 10^{18}P/Z_m^2\ge1166,\qquad 10^{18}\widehat\delta/Z_m^2\ge26323
$$
for every thermally admissible point of the widened segment. The unrestricted Wilson law would therefore have to leave this entire neighborhood to have nonpositive numerator at this period and mass.

## Period 48

Let $h$ be the weight of chain 1 and $1-h$ the weight of chain 0, with bare mass fixed at $-1/2592$. For each field average all 48 source times. The [receipts](ward_complete_origins48.json.xz) include seven complete records from timed-out job 6132045. Job 6132877 supplies its missing origin 46. Each record is checked against its field digest, origin, residuals and outward intervals.

In the basis $(1-h)^2,2h(1-h),h^2$, the three coefficients of $10^{18}P/Z_m^2$ lie in $[-2330,-2322],[-57378,-57355],[425060,425097]$. In the odds $h/(1-h)$ the constant and quadratic coefficients have opposite signs, so there is exactly one positive zero. Evaluation gives
$$
22408<10^5 h_P<22415,\qquad
71611\le10^{18}\widehat\delta(h_P)/Z_m^2\le71683.
$$
The denominator has two distinct zeros in $(1851,1912)/10^5$ and $(3154,3215)/10^5$. The four-origin pilot zero in $(89323,89333)/10^5$ violates the negative-spin slope bound at the tangent $x=129/125$.

Widen all six coordinates independently by $10^{-8}$. At $h=19/100$ and $h=13/50$ the widened numerator intervals in the same units are $[-6930,-746]$ and $[1259,9515]$. The three polarized denominator intervals on that segment are $[40745,57939],[60652,79676],[89453,110307]$. Every linear interpolation between these endpoint boxes has a numerator zero with $10^{18}\widehat\delta/Z_m^2\ge40745$.

For each such interpolation the projected six readings have a positive midpoint representation at the same four values of $x=e^E$, namely $1/5,49/50,101/100,50$. For transition energy $E$, the column of its full-source weight is
$$
 (x^8,x^{-8},-x^8\sinh E,x^{-8}\sinh E)^{\mathsf T}.
$$
Solve against the two spin norms and their centered differences. Cramer's rule on the endpoint boxes gives the following lower bounds on the four weights multiplied by $10^{24}$, in the displayed node order.
$$
\begin{array}{c|rrrr}
h&1/5&49/50&101/100&50\\\hline
19/100&2410015471&131029887401380098&98800305731173260&195\\
13/50&48172152582&11795181743960208&293386032091293959&265
\end{array}
$$
Linearity extends positivity through the entire interpolation. The first and last slope columns have nonzero determinant and fit the two mixing readings by the [same-source completion](three_readings_negative_ward_signal.md). The variable at this regular zero is the population weight at fixed bare mass. A zero obtained by varying the bare mass in the unrestricted Wilson law remains open. [Exact replay](check_ward_complete_origins.py)

The [ordered-current archive](ward_ordered_planes48.json.xz) contains both fields at all 48 origins. In the largest absolute entry norm, the distance from the signed two-field line to the six real symmetry conditions is between $8662/10^{12}$ and $8682/10^{12}$. Throughout the six-reading numerator-root bracket above the required correction is between $21522/10^{12}$ and $21543/10^{12}$. At the root the negative-spin matrix at $t-1$ has the largest absolute $EB-BE$ difference. Thus even the regular six-reading zero with a positive four-energy representation fails an ordered-current identity of the unrestricted law. The [rational replay](check_ward_ordered_orbits.py) includes the Wilson-weighted fundamental lifts. Internal OpenAI Codex reviewer `scope_review` independently reconstructed all 96 ordered readings and both enclosures from the Slurm receipts.

### Adding a third period-48 field

At $m=-1/2592$, $\beta=4\log48$, the third field is chain 3. The [29 receipts](ward_ordered_third48.json.xz) cover one center-weight calculation and 48 source origins. The first 24 allocations returned 17 complete origins. Four recovery allocations supplied the other 31. All three fields now have the same three clocks, two spins, full spatial sums and Wilson-weighted fundamental lifts.

For chain 3 the certified fundamental half-trace price is $35973/65536-1/250$. With $q=1/240000$ one has $80\cdot48^{-8(35973/65536-1/250)}<q$. The closed-face estimate bounds the probability of any lift defect by
$$
 \frac{(6\cdot48^4/80)q^6}{1-q-(6\cdot48^4/80)q^6}
 =\frac{1}{479997999999999999999999999}.
$$

In the largest absolute ordered-entry norm, the distance from mixtures of chains $0,1,3$ to the six current symmetry equations lies in $[6275,6293]/10^{12}$. The optimum over real weights summing to one is unique, with respective weights in
$$
 \frac{[20518888,20741020]}{10^8},\qquad
 \frac{[41658983,41790848]}{10^8},\qquad
 \frac{[37599698,37690563]}{10^8}.
$$
Thus even the best probability mixture has a strictly positive discrepancy.

To verify the optimum take half the electric–magnetic entry minus half the magnetic–electric entry at each clock and spin. This is the signed correction to an ordered entry. Form the three-by-three matrix $M$ with one row per field. Its columns are the negative half-difference at $(t-1,+)$, the positive half-difference at $(t-1,-)$ and the positive half-difference at $(t+1,+)$. With $\mathbf 1=(1,1,1)^{\mathsf T}$ put
$$
 d=\frac{\det M}{\mathbf1^{\mathsf T}\operatorname{adj}(M)\mathbf1},
 \qquad
 u^{\mathsf T}=d\,\mathbf1^{\mathsf T}M^{-1},\qquad
 v=d\,M^{-1}\mathbf1 .
$$
Cramer's rule at the $2^9$ interval corners gives $d>0$, $u,v>0$ componentwise and the stated bounds on $d,u$. All numerators and the common denominator are affine in each entry separately. The denominator has the same strict sign at every corner, so each quotient stays between its corner extrema. The other three half-differences at $u$ have absolute value strictly below the lower bound for $d$. For any normalized signed weights $w$, the three active coordinates have $v$-weighted average $w^{\mathsf T}Mv=d$. Since $v$ has positive entries summing to one, attaining $d$ forces all three to equal $d$, hence $w=u$. The [rational replay](check_ward_ordered_third48.py) verifies all 144 field–origin records. Internal OpenAI Codex reviewer `scope_review` independently solved the linear program in all seven nonempty weight-sign regions and checked all 512 corners.

### An event under the original gauge law

At the same fixed mass there is a gauge-invariant event of positive Haar measure on which the conditional Ward numerator vanishes, the conditional denominator satisfies the $40745/10^{18}$ floor after division by its own squared partition, and the six conditional readings admit the four energies above. Both histories are drawn independently from this one restricted Wilson–Majorana law.

Indeed, the measured bound $\operatorname{Re}D_0>1/100$ persists on open adjoint-link neighborhoods with $\operatorname{Re}D_m>0$ at $m=-1/2592$. On each neighborhood the Pfaffian is positive by increasing the mass continuously to large positive mass. Summing the Wilson-weighted fundamental lifts conditional on the adjoint links is a finite quotient of continuous functions with positive denominator. Each of the six conditional readings is therefore continuous there. Take neighborhoods so that each reading differs from its respective field value by less than $10^{-8}$. The two orbits under time translations and local gauge rotations are disjoint because the time-averaged $c_2$ intervals are disjoint. Compactness and invariance give two disjoint invariant neighborhoods with these same bounds.

Within either neighborhood cut on the lattice sum of squared fundamental plaquette traces. This scalar is center blind and gauge and translation invariant. It is real analytic and nonconstant on the connected finite link manifold (vary a single link from the identity), so each level has Haar measure zero. Varying its threshold continuously sweeps the restricted vacuum weight from zero to the full neighborhood weight. Retain a positive piece of the first neighborhood small enough that adding the second in full would give chain-1 neighborhood weight fraction greater than $13/50$. Now vary only the threshold on the second neighborhood. The mass, bare gauge action, Pfaffian and first piece all stay fixed. The fraction crosses $19/100$ and $13/50$ continuously.

At each intermediate fraction the two component means belong to the widened field boxes. Holding these means fixed for the Bernstein evaluation places their mixture between points of the two widened endpoint boxes, even though the actual second component mean varies with the threshold. The bounds above give opposite signs at the endpoints and the positive denominator floor throughout. Continuity of the six integrals yields the claimed event. The restriction enters both the marked integral and its vacuum, as in the [November source normalization](../qcd/MASS_BRIDGE.md). Removing this event restriction remains the physical B08 question.

## Six-trace fits at the two finite-field numerator zeros

Keep $m=-1/2592$, $\beta=4\log N$, the Wilson-weighted fundamental lifts and the full origin averages of the two-field mixtures above. Their mixture weights run over the entire certified brackets of $h_P$. Use the real ordered entries and the same two real coefficients in all rows. The residual of a row with mass, mixing and supercurrent readings $c_i,\tau_i,s_i$ is $s_i+A\tau_i+\mathfrak m c_i$. The three-row test uses the full scalar and the electric and magnetic temporal-gamma rows. The six-row test uses both traces of all three spectators. Each entry below encloses the minimum maximum absolute residual in the original lattice units multiplied by $10^{12}$.

| Period | Three rows | Six rows | Six rows at $\mathfrak m=0$ |
|---|---:|---:|---:|
| $42$ | $[35858,37010]$ | $[44461,44803]$ | $[150861,151201]$ |
| $48$ | $[71717,72211]$ | $[100404,100693]$ | $[102553,103002]$ |

The six-row optimizer is unique throughout both brackets. At $N=42$ its active rows are the two full traces and the magnetic scalar trace. At $N=48$ they are the full scalar, electric scalar and magnetic temporal-gamma traces. Its fitted mass obeys $28546\le10^5\mathfrak m\le28653$ and $-1308\le10^5\mathfrak m\le-1236$, respectively. At the exact numerator zeros the original two full traces alone admit $\mathfrak m=0$. The additional traces change that calibration even when both coefficients are freely refitted. The [fixed-period weak-coupling result](ordered_electric_holdout.md#the-exact-minimum-for-all-six-physical-traces) has a different set of active constraints.

**Calculation.** Restrict the source column of each ordered plane to the indicated spectator before applying the original sum, spin difference and centered time difference. For any three rows whose two coefficient columns have rank two, take the cyclic minors $q_i=c_j\tau_k-c_k\tau_j$. Their exact optimum is
$$
 \frac{|q_1s_1+q_2s_2+q_3s_3|}{|q_1|+|q_2|+|q_3|}.
$$
The numerator is invariant under adding either coefficient column to the residuals. The three attainable residuals fill the plane with this signed sum, and the bound is attained by residuals with the signs of the three minors, up to a common sign.

For the six-row test start from $(10^6\mathfrak m,10^6 A)=(285998,-4811)$ at $N=42$ and $(-12720,-281428)$ at $N=48$. In each indicated active triple the cofactor signs agree with the trial residual signs up to one common sign. Its optimum is a positive weighted average of the three signed trial readings. Equating the three signed residuals gives two linear equations for the coefficient corrections. Their determinant interval excludes zero. Substitution shows that each of the other three errors has magnitude strictly below the lower endpoint for the optimum. Strict positivity of the three dual weights forces all three equalities at every minimizer, proving uniqueness.

At zero fitted mass, requiring all errors to be at most $t$ gives six closed intervals for $A$. When each $\tau_i\ne0$ their common intersection exists exactly when all pairs intersect. The exact optimum is therefore
$$
 \max_{i<j\;\mathrm{trace\ rows}}\frac{|\tau_i s_j-\tau_j s_i|}{|\tau_i|+|\tau_j|}.
$$
A single zero slope instead imposes $t\ge|s_i|$, also recovered by pairing it with any nonzero slope. The [rational replay](check_ward_six_trace_fit.py) checks all fifteen denominators, the field digests and all 180 field–origin records through the original readers. The statements concern the specified mixtures. The unrestricted signed measure still requires its own physical readings. Internal OpenAI Codex reviewer scope_review independently reconstructed both spectator columns from the ordered matrices, checked the unique active triples, and bounded the zero-mass problem by pairwise interval intersection.

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer scope_review independently verified the period-36 ordered coefficients and all eight upper endpoints, and reconstructed the 84 period-42 field–origin readings, both zeros, the tangent exclusions and the widened determinant bounds. The reviewer also reconstructed both complete period-48 orbits, the regular zero, its perturbation bounds and its four energy weights.
