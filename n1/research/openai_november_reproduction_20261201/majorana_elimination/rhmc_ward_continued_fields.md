# Both Ward signs after all 36 source times and all fundamental lifts

Wilson–Majorana B08, [Issue 107][issue]. At $N=36$, $\beta=4\log 36$, $m=-1/2592$ and separation $12$, eight saved adjoint gauge fields have all six Wilson–Majorana source coordinates at every temporal origin. Integrate the fundamental lifts on each field with their original Wilson weights and then average the 36 origins uniformly. The Pfaffian is positive and constant on each field's lifts.

Let $h$ be the probability assigned to the hot-start fields. In the first table the fields have equal weights within each initialization group. The two histories are independent draws with replacement. For the original mass, mixing and supercurrent columns $c,\tau,s$, the numerator is $P=\det(\bar\tau,\bar s)$ and the denominator is $\widehat\delta=\det(\bar c,\bar\tau)$, where bars are the means under this discrete law. Both use the [same insertions][qcd] and [same vacuum normalization][su5]. The field probabilities are specified inputs.

| Saved chains | $10^{18}P$ at $h=1/2$ | $10^{18}\widehat\delta$ at $h=1/2$ | $10^5h$ at $P=0$ | $10^5h$ at $\widehat\delta=0$ |
|---|---:|---:|---:|---:|
| 0, 1 | $[-5638661,-5638462]$ | $[-8252058,-8251634]$ | $[15357,15359]$ | $[18590,18593]$ |
| 0, 1, 2, 3 | $[-10648917,-10648719]$ | $[-27060909,-27060450]$ | $[4796,4798]$ | $[5454,5455]$ |
| 0 through 5 | $[-9666082,-9665862]$ | $[-25415562,-25415039]$ | $[10696,10698]$ | $[10268,10270]$ |
| 0 through 7 | $[-11114738,-11114522]$ | $[-29871608,-29871095]$ | $[11073,11075]$ | $[10861,10862]$ |

Even chains started cold and odd chains started hot. For either determinant its polynomial in $h$ has coefficients in order cold–cold, mixed, hot–hot. In the four-field calculation the enclosing intervals multiplied by $10^{18}$ are
$$
\begin{array}{c|rrr}
 &\mathrm{cold,cold}&\mathrm{cold,hot}&\mathrm{hot,hot}\\
P &[31210,31223]&[804438,804636]&[-44235758,-44235366]\\
\widehat\delta &[167123,167150]&[1781249,1781704]&[-111973258,-111972355].
\end{array}
$$
Their weights are $(1-h)^2,2h(1-h),h^2$. Dividing by $(1-h)^2$ gives a quadratic in $h/(1-h)$ with opposite constant and leading signs, hence exactly one positive simple root. The [replay][replay] bisects with outward rational intervals. The bare mass stays fixed.

## Arbitrary probabilities on the same four fields

At each $h$, the largest numerator puts the cold weight on 0 and the hot weight on 1. The smallest puts them on 2 and 3. Indeed in each cold–cold, cold–hot and hot–hot sector the largest pair coefficient occurs respectively at $(0,0),(0,1),(1,1)$, and the smallest at $(2,2),(2,3),(3,3)$. The replay checks these strict orders. All three minimum coefficients are negative. Thus all four-field laws with $10^5h\ge15359$ have negative numerator. For $10^5h\le15357$ both strict signs occur. The exact transition is the first numerator root in the table.

For the denominator a cold field paired with hot field 1 always exceeds the same cold field paired with 3. Hot–hot coefficients decrease strictly in order $(1,1),(1,3),(3,3)$. Thus the maximum for prescribed cold weights puts all hot weight on 1, and the minimum puts it on 3. The denominator is concave in the cold fraction assigned to 2 because the sum of its two cold diagonal coefficients is less than twice the mixed cold coefficient. Its minimum therefore occurs at a cold endpoint. With hot field 3, the $10^5h$ roots for cold fields 0 and 2 lie respectively in $[5207,5209]$ and $[1009,1011]$. All denominators are positive through $10^5h=1009$ and a negative denominator exists from $10^5h=1011$ onwards.

Write $d_{ij}$ for the denominator coefficient on fields $i,j$. With hot field 1, the derivative toward cold field 2 evaluated at cold field 0, divided by $2(1-h)$ for $h<1$, is $(1-h)(d_{02}-d_{00})+h(d_{21}-d_{01})$. It is negative at $h=1/20$ and $h=1$ by the interval checks. Concavity makes field 0 the maximizing cold field throughout this range. Thus all denominators are negative for $10^5h\ge18593$. For $15359\le10^5h\le18590$ every numerator is negative, while the denominator takes both signs and vanishes at an intermediate assignment.

At $h=1/2$ with equal within-group weights, outward enlargement of each of the six mean coordinates by $12/10^7$ in both directions preserves both negative determinant signs. The exact physical spin inequality $c_2\ge |c_1|$ forces at least one mass-coordinate deviation above this tolerance. The [three-reading sign test and thermal calibration](three_readings_negative_ward_signal.md) give the lower bound and a different finite reference that meets the projected moment constraints.

## Testing the four-field calibration on two additional fields

At the four-field comparison weight $h=7/125$, adding fields 4 and 5 and keeping equal weights within each initialization group gives
$$
 10^{18}P\in[177590,177624],\qquad
 10^{18}\widehat\delta\in[475393,475479].
$$
Both now have the opposite sign. The six-field upper bounds for $10^{12}(c_2-c_1)$ are $421389$ on the cold mean and $-5482353$ on the hot mean. Since $13(421389)-5482353=-4296$, every mixture compatible with the necessary physical condition $c_2-c_1\ge0$ has $h<1/14$.

For the six fields the lower endpoints of the cold–cold, mixed and hot–hot coefficients, in units of $10^{-18}$, are $(87916,2219727,-43191713)$ for $P$ and $(348981,4869553,-111750345)$ for $\widehat\delta$. Both quadratics in $h$ are strictly concave by their upper bounds on the second difference. For each triple the value at $1/14$ is bounded below by $(169a+26b+c)/196$, where $a,b,c$ are these three lower endpoints. The two bounds exceed $149892$ and $376713$, respectively. Comparison with the cold endpoints gives
$$
 c_2\ge c_1\quad\Longrightarrow\quad
 10^{18}P\ge87916,\qquad 10^{18}\widehat\delta\ge348981 .
$$
This result applies to the six-field law with one variable initialization weight and equal probabilities within each group. The four-field and six-field boxes at $h=7/125$ also admit strictly positive midpoint weights on the **same four energies**. Take $e^E=1/12,9/10,19/10,9/4$ in the [thermal moment construction](three_readings_negative_ward_signal.md). After widening all six coordinates by $4/10^9$, the lower endpoints of the weights multiplied by $10^{18}$ are $(184,1316442410,18210719469,2033048466)$ for four fields and $(10094,3362751534,27282872073,626199633)$ for six. The two boxes preserve opposite determinant signs throughout.

The [eight-field calculation](ward_thermal_weight_floor.md) gives opposite thermal-compatible signs on the full bank, a strictly positive denominator at an intermediate mixture zero, and bounds on the least field probability.

## Computations

Each solve retains the field digest and the antiperiodic seam, and certifies a residual below $10^{-13}$ with a four-dimensional Hermitian-part lower bound above $1/100$ at zero mass. The [center-price estimate][center] bounds all lifts. For six additional period-36 fields, sixteen integer redistributions per field give a per-face lower price at least $35403/65536-1/250$. With $q=1/30000$ the value $80\cdot36^{-8(35403/65536-1/250)}$ is below $q$. Writing $A=(6\cdot36^4/80)q^6/(1-q)$, the probability of any center defect is at most $A/(1-A)$. Widen each row coordinate by $2\cdot576\cdot105$ times its defect bound. [Slurm outputs and input hashes][data]

The first two fields also have independently repeated kinetic certificates on all 72 spatial slices. Their least side-three floors are $30978/2^{20}$ and $30925/2^{20}$. Both values of $\beta E_{\min}/V$, with $E_{\min}$ the minimum action over fundamental lifts, lie between $421/100$ and $495/100$. The archive includes separate matched sea-and-valence continuations at periods 36, 42 and 48. Their secants concern the specified starts, batches and source origins.

Run the accompanying Python replay with assertions enabled. Li Botao, human operator. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewer scope_review independently reconstructed the four-field determinants, the two equal-stratum roots, all six center prices and the perturbation bound.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: ../qcd/MASS_BRIDGE.md
[su5]: ../chiral/MAJORANA_SOURCE_BRIDGE.md
[replay]: check_rhmc_ward_continued_fields.py
[data]: rhmc_ward_continued_fields.json.xz
[center]: ward_temporal_center.md
