# Strict decrease of the absolute heavy Ward weight

Wilson–Majorana B08, [Issue 107][issue], Li Botao, human operator. OpenAI Codex calculation. Separate internal OpenAI Codex reviewer `scope_review` rederived the sign-crossing identity, enclosed both numerical witnesses directly and checked the neighborhood constants. Use the [common-midpoint numerator](heavy_ward_midpoint_reflection.md) at $m=-1/2$ and $N=36$. On two independent fields consider its real exchange-symmetrized cofactor kernel $K$ under the normalized product of the two pure Wilson probabilities. Its integral is $P/Z_N^2$. The diagonal kernel $K_{\rm diag}$ has the same integral. Reflection of both fields preserves the two Pfaffians, fixes $K_{\rm diag}$ and reverses $K-K_{\rm diag}$. Applying $(|x+y|+|x-y|)/2=\max(|x|,|y|)$ yields exactly
$$
 \mathbb E|K|-\mathbb E|K_{\rm diag}|
 =\mathbb E\big[(|K-K_{\rm diag}|-|K_{\rm diag}|)_+\big].
$$
Here $(x)_+=\max(x,0)$. This is an identity for the total variations of the two signed marked measures, each with the same original squared vacuum normalization.

**A strict physical comparison.** Translate the first recorded field (seed 906871) to base source time 14 and the second (seed 907127) to base time 13. In each field the later clock starts one step before its own base. On this pair the divided diagonal and odd readings, before the two positive Pfaffian factors, obey
$$
 10^{26}K_{\rm diag}^{\rm divided}\in[-32118,-31788],
 \qquad
 10^{26}(K-K_{\rm diag})^{\rm divided}\in[128538,128689].
$$
Thus the two values related by reflection have opposite signs. These are two ordinary gauge configurations. Both extend to open sets of positive product measure at every finite positive stiffness. In particular, the displayed total-variation difference is strictly positive. Under absolute-Pfaffian sampling the corresponding statement for absolute first moments holds after the common positive change of normalization. It requires no second moment. If $P\ne0$, dividing its absolute value by the smaller absolute marked integral strictly increases the mean sign magnitude.

For the four-origin prescription take the field from seed 907127 in both slots as a point at which to test continuity. Its divided diagonal and odd readings times $10^{26}$ belong to $[-10875,-10742]$ and $[-12086,-12020]$. This pair proves strict contraction on an open product neighborhood. It is excluded from the independent-seed sample average. Further averaging the reflected kernel over independent temporal translations can only decrease its absolute first moment by Jensen's inequality. The full translation-and-reflection average therefore inherits strict improvement relative to the unreflected common-midpoint estimator.

For any real integrable kernel on a fixed probability space, Cauchy–Schwarz bounds its reweighted second moment under a proposal with density $h$ by $\int K^2/h\ge(\int|K|)^2$. Taking $h=|K|/\int|K|$ attains the bound on its support. The strict improvement in total variation thus lowers the best possible second moment over joint importance proposals for this same product integral. This variational statement supplies no sampling oracle for the optimal proposal.

**All temporal origins at the first physical period.** Average each field's complete one-history rows over its 36 temporal translations before pairing the two fields. At a fixed field, shifting the later source permutes this sum exactly. The interval replay verifies equality of both endpoints of every complex plane box under this permutation. For seeds 906871 and 907127, in divided field units,
$$
 10^{26}K_{\rm raw}^{\rm orbit}\in[4830,4923],\qquad
 10^{26}K_{\rm diag}^{\rm orbit}\in[4910,4945],\qquad
 10^{26}(K_{\rm raw}-K_{\rm diag})^{\rm orbit}\in[-57,-45].
$$
The signed estimator after both time averaging and reflection is positive on this sampled pair. Both gauge histories began at identity and each executed one trajectory of length $1/100$. Averaging all source positions removes the choice of temporal origins. The interacting ensemble mean and its sign remain open.

In each history partition the circle into the nine cosets of $\{0,9,18,27\}$ and place equal weight on each of the 81 ordered pairs of cosets. Each pair supplies a four-origin mean on *each* of the two histories. Averaging the pair numerators recovers the all-origin result by bilinearity. In each row below the counts and the mean absolute readings are exact coset enumerations up to the certified field-read intervals.

| Source placement | Raw positive / negative | Diagonal positive / negative | $10^{26}$ mean absolute raw | $10^{26}$ mean absolute diagonal |
|---|---:|---:|---:|---:|
| Fixed | 41 / 40 | 44 / 37 | [25685,25979] | [24195,24285] |
| Common midpoint | 47 / 34 | 45 / 36 | [23485,23749] | [22292,22376] |

The fixed-source four-origin raw mean absolute reading exceeds the magnitude of the all-origin raw reading by at least $20762\cdot10^{-26}$ on this pair. Independent uniform translations preserve the Wilson product law and its two Pfaffians. At every pair, the orbit mean of the absolute reading dominates the absolute orbit mean by Jensen's inequality. This strict witness persists on an open set. Thus averaging all temporal origins strictly decreases the *unrestricted* pure Wilson total variation even starting from the original fixed-source four-origin estimator. A further common reflection can only decrease it there. For the diagonal estimator the finite coset variance times $10^{52}$ is in $[947821566,954318096]$ with the source fixed and $[837423959,843286920]$ with the midpoint fixed. These are conditional variances over source choices on the two saved fields. The 81 coset pairs share those same two histories.

Run `python3 -IB check_heavy_ward_time_orbits.py` to replay the [56 additional source origins](heavy_ward_time_orbits.json.xz) together with the [16 previously archived physical origins](heavy_ward_reflection.json.xz), the reflected sign witnesses and the 81 coset comparisons.

**Strict reflection gain after all translations.** The first two comparisons leave a further question. Once all temporal origins have already been averaged, can the remaining reflection still strictly decrease the absolute marked integral? Pair the full orbit of seed 907127 with the [analytic Cartan pulse](ward_matched_flux_orbits.md) at $N=36$. This is a separate existence witness. In the source construction keep the magnetic flux $B=2\sin\theta$, $\theta=2\pi/36^2$, the direction-three toron and the temporal pulse of widths six and two. Choose its angle $0<u<\pi/6$ by
$$
 \sin u\sin(3u)=\tfrac{486}{5}\sin^2\theta .
$$
The left side increases from zero to $1/2$ on this interval, and $0<(486/5)\sin^2\theta<(486/5)(2\pi/36^2)^2<1/2$. The charged toron gap is independent of this angle, and the neutral antiperiodic propagator is free. The oriented Pfaffian is positive. All three original lags have electric clover product $X=-(2/36)(2\sin u)(2\sin 3u)$, so $X/B^2=-27/5$. The electric–magnetic entries vanish in the spin trace.

In the pulse notation $b/f=2^{-12}$ and $\kappa=-3/4$. Divide the analytic field rows by $2\kappa B^2 f$. Direct differentiation of its two full-current readings gives
$$
 \frac{(\delta_t c_2,\delta_t c_1)}{2\kappa B^2 f}
 =\big((1-X/B^2)(1-b/f),-(1+X/B^2)(1+b/f)\big).
$$
Subtract the pure magnetic slopes from the pure electric slopes to get the diagonal spin sum and spin difference
$$
 \big(-(1+X/B^2)(1-b/f),(1-X/B^2)(1+b/f)\big)
$$
in the same units. Its odd slope is zero. Insert these rows and the actual 36-origin rows of seed 907127 into the two orders of the determinant. In divided field units, multiplying by $10^{18}/(2\kappa B^2f)$ encloses the even pair term in $[-74305,37568]$ and the odd term in $[205187,242476]$. The odd magnitude strictly exceeds the even magnitude. Multiplication by the two actual positive Pfaffians preserves this comparison. Both fields are regular, hence their neighborhoods again have positive product Wilson probability at every finite $\beta>0$. This proves strict contraction of the absolute signed weight from **full-origin raw to full-origin reflected** at the first physical cutoff. The analytic pulse is used only in this proof and is excluded from the quoted RHMC pair reading. The mixed pulse calculation was supplied by the separate internal OpenAI Codex reviewer `scope_review` and independently recalculated in the spin-sum basis.

**Quantitative neighborhoods.** Let $V=36^4$ and perturb every fundamental link of either field by quaternion chord at most $r=10^{-33}$. The four directional Wilson shifts change the full operator by at most $8r$. The certified central singular floors exceed $173/1000$, so throughout both balls $\|D_W^{-1}\|\le6$ and the inverse changes by at most $288r$. Each electric or magnetic blade contains three clovers of norm at most two. The four plaquette products in each clover change by at most $4r$ each, with coefficient $1/2$. Balancing the source-sheet and sink-sheet sums with $N^{-3/2}$ on each gives blade operator norm at most six and change at most $24r$. The spin projection has rank two. Each ordered projected plane entry has magnitude at most $432$ and changes by at most
$$
 2(24\cdot6\cdot6+6\cdot288\cdot6+6\cdot6\cdot24)r=24192r.
$$
Centered differences and origin means have total absolute coefficient one. A full spin sum or difference has eight plane terms. The odd or diagonal spin contrast has four. The product rule bounds the change of either divided pair contrast by
$$
 (8\cdot24192\cdot4\cdot432+8\cdot432\cdot4\cdot24192)r
 =668860416r.
$$
Consequently the excess of the divided odd magnitude over the divided diagonal magnitude remains greater than $9\cdot10^{-22}$ on the two balls. For the four-origin estimate in the [first measurement](heavy_ward_midpoint_reflection.md), the magnitude of the divided odd correction alone remains greater than $9\cdot10^{-24}$.

The oriented Pfaffian is positive throughout each ball by continuity along shortest link paths within it. Its magnitude is the product of the $6V$ paired singular values. All exceed or equal $1/6$ there, and each is at most $15/2$ everywhere. Hence each Pfaffian divided by the pure Wilson mean Pfaffian is at least $45^{-6V}$. Each link ball contains the angular ball of radius $r$ on $S^3$, with normalized Haar volume at least $r^3/24$ by the density $2\sin^2\theta/\pi$. The Wilson plaquette energy is between zero and $12V$. The product Wilson probability of the two balls is at least $e^{-24\beta V}(r^3/24)^{8V}$. For every finite $\beta>0$ this gives
$$
 \mathbb E|K|-\mathbb E|K_{\rm diag}|
 \ge 9\cdot10^{-22}\,45^{-12V}e^{-24\beta V}(r^3/24)^{8V}
$$
for the single-base estimator. At the four-origin point witness the excess exceeds $1144\cdot10^{-26}$ before thickening. Subtracting $2\cdot668860416r$ leaves more than $10^{-23}$ on the product neighborhood. Thus the four-base total-variation difference has the same bound with $10^{-23}$ in place of $9\cdot10^{-22}$. The independent-seed four-base variance witness gives
$$
 \operatorname{Var}(K)-\operatorname{Var}(K_{\rm diag})
 \ge (9\cdot10^{-24})^2\,45^{-24V}e^{-24\beta V}(r^3/24)^{8V}
$$
for the four-base estimator. At the required stiffness the exponential factor equals $36^{-96V}$. Neither bound fixes the sign of the common integral. The factors of the signed Pfaffian in the proof are those of the original Wilson–Majorana regulator.

At the same heavy mass, and also at the scoring endpoint, the [full-origin reflected absolute-law estimator has two divergent one-sided second moments](reflected_ward_poles.md). A [two-field change of measure](two_field_ward_estimator.md) gives a bounded reading throughout the scoring mass cap.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
