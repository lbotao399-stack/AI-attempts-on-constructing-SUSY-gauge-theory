# The short-clock test and the signed numerator on matched period-42 and period-48 fields

Wilson–Majorana B08.3.3, [issue 107][issue], input [bbd6eed0][input]. At $N=42$ use the three archived [parents][parents] numbered 0, 2, 3, each with seven absolute-Pfaffian RHMC proposals at each sea mass $m=\pm1/2592$. Each measurement uses the same valence mass and the six origins $0,7,14,21,28,35$. The paired seeds are the same across masses. Each mass accepted respectively 0, 4 and 4 proposals. The [six complete cluster receipts][data] include $36$ origin measurements, their ordered planes at all $42$ lags and unfiltered direct Ward rows. There were four direct spin solves and four plane solves per origin.

The period-42 and period-48 seven-proposal continuations used $\beta=4\log36$ in the gauge action. The original parent campaigns set $\beta=4\log N$. The measured descendants record the continuation stiffness in their configuration names. The fundamental-lift calculations below apply their specified Wilson weights to each saved field. [Run inputs and complete period-48 orbit](ward_period48_original_spin.md)

For each field average its six source origins. For a pair take the two factors on their respective fields. The following enclosures use either all six ordered distinct pairs with equal weights, or nine equal-weight pairs with replacement. $W$ is the full-source Wronskian, $P$ the numerator and $\widehat\delta$ the denominator in the representative one-history normalization. In the signed vacuum the corresponding normalized determinants are $P/Z_N^2,\widehat\delta/Z_N^2$.

| Mass | Pair sampling | $10^{18}W(14)$ | $10^{18}P(14)$ | $10^{18}\widehat\delta(14)$ |
|---|---|---:|---:|---:|
| $-1/2592$ | Distinct | $[2229010,2229544]$ | $[363868,363932]$ | $[1141897,1142023]$ |
| $-1/2592$ | With replacement | $[1105249,1105788]$ | $[-14349,-14284]$ | $[207647,207774]$ |
| $1/2592$ | Distinct | $[2198012,2198509]$ | $[359732,359791]$ | $[1127207,1127323]$ |
| $1/2592$ | With replacement | $[1092749,1093250]$ | $[-12912,-12852]$ | $[208159,208276]$ |

For the six distinct pairs, the early $U(j)=W(j)/(21-j)$ has $10^6U(5)/U(4)$ in $[114332,114334]$ at negative mass and $[114151,114153]$ at positive mass. Both clear the finite numerical threshold $1/11$ in the [analytic test][strip]. For the nine pairs, $10^{18}W(4)$ lies in $[-2114445287469,-2114444771353]$ and $[-2101667629273,-2101667146406]$ respectively. Both violate physical positivity.

Every nonnegative mixture of the six symmetrized field pairs violates physical positivity at one or more of the clocks $7,17,19$. For each pair form
$$
 \frac{W(7)+2^{16}W(17)+2^{19}W(19)}{1+2^{16}+2^{19}} .
$$
Compute each ordered $W(j)$ as $-2[p_+(j)\partial p_-(j)+p_-(j)\partial p_+(j)]$, with full electric plus magnetic rows $p_\pm$ and the native centered difference $\partial$. The maximum upper endpoint of this statistic over the six pairs is strictly below $-15450/10^{18}$ and $-15364/10^{18}$ at negative and positive mass respectively. A convex mixture has the same upper bound. The gauge-integrated physical Wronskians at these clocks are positive by their [positive-gap expansion][pair]. Hence some Wronskian of every mixture misses the physical value by more than the stated magnitude.

The enclosures refer to the saved representatives. For parent 0 the two descendant files have identical link bytes to the input. Replacing the eight-byte big-endian stored plaquette at byte offset 20 by the descendant's checksum changes the parent SHA-256 from c9fff08366b2b3ef2ca53ab48eccb28ed5dca5fe90442530955f450763c73d95 to b8afaf31cfb1ba802b6548205f159ceae85f7b8ea873a7e552c40b40761fe829, the digest of both outputs. The link payload digest is da431120dd52ffcd148dd72c05c530d43a6cc467370c2abe37678f9a160f73e2. Thus the parent-0 fundamental-lift defect probability bound $303/10^{28}$ carries over. The other two parents at each mass require their own comparison. All measured spatial Wilson floors exceed $1/100$, giving positive Pfaffian orientation on the representatives at both masses by continuation to positive mass. The sampling error under the original signed vacuum is open.

## Independent histories with arbitrary signed single-field weights

Give the three fields real weights $w$ with sum one. For clock $j$ let $W(j)$ here denote the symmetric three-by-three matrix obtained by averaging the two orderings of each field pair. The resulting independent-history reading is $w^T W(j)w$. Average these matrices at clocks $(7,16,17,18,19,20)$ with positive integer weights $(1,33954,54792,70908,176995,315989)$, dividing by their sum $652639$. Call the resulting symmetric matrix $M$.

The upper endpoint for each diagonal entry plus the sum of the maximum absolute endpoints of the two off-diagonal entries in that row is enclosed as follows. The rows are in parent order $(0,2,3)$ and the displayed bounds are multiplied by $10^{18}$.

| Mass | Parent 0 | Parent 2 | Parent 3 |
|---|---:|---:|---:|
| $-1/2592$ | $[-1415,-1414]$ | $[-1415,-1414]$ | $[-1419,-1418]$ |
| $1/2592$ | $[-1415,-1414]$ | $[-1415,-1414]$ | $[-11791,-11790]$ |

The rational upper bounds before outward rounding are strictly below $-1414$. Using $2|w_i w_k|\le w_i^2+w_k^2$ on the three off-diagonal pairs and $(w_0+w_2+w_3)^2\le3\|w\|_2^2$ gives
$$
 w^T M w < -\frac{1414}{10^{18}}\|w\|_2^2
          \le -\frac{1414}{3\cdot10^{18}} .
$$
At least one of the six Wronskians therefore misses the positive physical reading by more than $1414/(3\cdot10^{18})$ for **every** real normalized reweighting. The two histories use the same single-field weights. The bound is independent of their total variation.

The same test bounds the discrepancy of the original one-history spin readings. Write $\epsilon$ for their largest absolute error, for either spin at each of the six clocks and its two neighbors, relative to the physical signed-vacuum values. A centered difference has error at most $\epsilon$. For each clock and spin take the Euclidean norms of the three measured full readings and, separately, of their three centered differences. Sum these norms over both spins and take twice the six-clock weighted mean. Rational upper bounds for this coefficient are $3974/10^9$ and $3930/10^9$ at the negative and positive masses. Expanding each product in the Wronskian bounds the error of its six-clock mean by
$$
 (3974/10^9)\,\epsilon\|w\|_2+4\epsilon^2.
$$
For $q=7/(2\cdot10^{10})$ one has $(3974/10^9)q+4q^2<1414/10^{18}$. Physical positivity forces $\epsilon>q\|w\|_2\ge q/\sqrt3>2/10^{10}$. This lower bound is in the original one-history reading units. The implication from the row bounds to the quadratic estimate and this last scalar implication were checked in [Lean 4.32.0](WardMomentExtrema.lean) with `--trust=0`; the Python replay supplies the rational interval premises.

## The complete temporal orbit on period-42 parent 0

Keep the same field and masses. Twelve [cluster receipts][origin42] complete the remaining 36 origins at each mass. The same-link identity above allows the six previous origins to be used directly. The fundamental-lift bound is included.

| Mass | Origins | $10^{18}P(14)$ | $10^{18}\widehat\delta(14)$ |
|---|---:|---:|---:|
| $-1/2592$ | 6 | $[-90444,-90379]$ | $[269697,269778]$ |
| $-1/2592$ | 42 | $[4627,4636]$ | $[31447,31462]$ |
| $1/2592$ | 6 | $[-89198,-89137]$ | $[264134,264209]$ |
| $1/2592$ | 42 | $[4541,4550]$ | $[30802,30816]$ |

Each determinant uses the product of the two origin-averaged factors. The numerator changes sign at both masses. At negative mass the complete average already has the opposite sign to the required gauge-integrated endpoint.

On a fixed invertible field write the contracted reading as the original [ordered plane trace][planes] from time $h$ to $h+j$, for $1\le j<N$. Hermitian conjugation interchanges source and sink. Each real clover bivector is anti-Hermitian and commutes with $\gamma_5$; the two anti-Hermitian signs cancel. Wilson $\gamma_5$-Hermiticity takes the adjoint propagator back to the propagator with exchanged endpoints, and $\gamma_5$ exchanges the two temporal spin projectors. Writing the reverse propagation as the forward separation $N-j$ inserts the antiperiodic sign. This cancels the change of the coherent external spin prefactor $-\sigma$. Thus the complex ordered reading equals the conjugate of the reading at origin $h+j$ modulo $N$, separation $N-j$, opposite spin and exchanged planes. Translation of the origin permutes the complete average. The resulting full-spin reflection identity holds separately on each field and hence under any averaging of its fundamental lifts. It also holds on a subset of origins invariant under this translation. The [replay][orbitcheck] checks intersection of both real and imaginary intervals for every exchanged pair on all $42$ origins at both masses.

Replace only parent 0 by its complete orbit in the three-field panel; parents 2 and 3 retain their six-origin representative measurements. For this panel the former six-clock diagonal bound loses its negative upper bound. The four clocks $8,17,19,20$ with positive weights $10,132839,209577,283544$ give a new certificate. After dividing by the sum of these weights, each diagonal plus its off-diagonal radius is strictly below $-3690/10^{18}$ at both masses. The single-history linear cost is less than $3870/10^9$. Since $(3870/10^9)(9/10^{10})+4(9/10^{10})^2<3690/10^{18}$, every normalized real reweighting misses a full spin reading by more than $5/10^{10}$. This tests unequal origin coverage across the three fields. The complete gauge average is still open. Internal OpenAI Codex AI reviewer scope_review rehashed both archives, independently decoded the raw hexadecimal endpoints, checked 13,776 complex reversal pairs per mass, and reproduced the determinant and four-clock bounds.

## Period 48

At each sea and valence mass $m=\pm1/2592$ the seven proposals on each of parents $0,1,3$ were rejected. The [six receipts][data48] contain the ordered planes at every lag from eight equally spaced origins per field. A scan attached to each allocation pins its actual measured file. The smallest of the three redistribution maxima is $35973/65536$. The [fundamental-lift contour bound][lift] with $q=1/240000$ gives defect probability at most $[6\cdot48^4 q^6/(80(1-q))]/[1-6\cdot48^4q^6/(80(1-q))]$. Multiplication by $4\cdot36\cdot105$ costs less than $32/10^{24}$ per ordered plane coordinate. The following enclosures include the lifts and solver errors.

| Mass | Pair sampling | $10^{18}P(16)$ | $10^{18}\widehat\delta(16)$ |
|---|---|---:|---:|
| $-1/2592$ | Distinct | $[93033,93057]$ | $[77110,77170]$ |
| $-1/2592$ | With replacement | $[147599,147623]$ | $[207365,207425]$ |
| $1/2592$ | Distinct | $[91465,91487]$ | $[76249,76304]$ |
| $1/2592$ | With replacement | $[144960,144982]$ | $[203555,203610]$ |

Every convex mixture of symmetrized pairs violates positivity at clock $8$ or $15$. The maximum of $[W(8)+30000W(15)]/30001$ is below $-5873/10^{18}$ and $-5743/10^{18}$ at the respective masses.

For arbitrary real normalized single-field weights take $\Delta W(j)=W(j)-W(j+1)$. The physical statistic $[48\Delta^2 W(21)+\Delta^3 W(15)]/200$ is nonnegative. Each positive-gap term in $W$ has clock factor $\sinh[(24-j)v]$. Applying $\Delta$ changes $\sinh$ into $\cosh$ and conversely, shifts the argument by $-v/2$ and multiplies by $2\sinh(v/2)$. Both resulting arguments are positive. The absolute sum of the expanded clock coefficients after division by 200 is one. For the measured matrix use $d=(50,25,7)$ in parent order. The upper bounds for $M_{ii}+\sum_{k\ne i\;\mathrm{fields}}(d_k/d_i)|M_{ik}|$ are strictly below $(-864,-911,-988)/10^{18}$ at negative mass and $(-869,-1037,-1207)/10^{18}$ at positive mass. Weighted Young's inequality on each cross term gives $w^TMw<-(860/10^{18})\|w\|_2^2$. The linear error cost in the single-history estimate above is less than $936/10^9$. Since $(936/10^9)(9/10^{10})+4(9/10^{10})^2<860/10^{18}$, at least one full spin reading misses its physical value by more than $5/10^{10}$.

Coherent adjunction also gives $p_+(j)=p_-(48-j)$ on the complete signed vacuum. For each field $i$ and clock $j\in\{3,4,45\}$ form the matrix entries $10^6[p_{+,i}(j)-p_{-,i}(48-j)]$. Write $A$ and $B$ for the interval midpoint and radius matrices. The exact matrix $R$ obeys $|R-A|\le B$ entrywise. With the induced column-sum norm, $\|A^{-1}\mathbf1\|_1<69/250$ and $\|\,|A^{-1}|B\,\|_1<1/40000$. Hence $Rp=\mathbf1$ has $\|p\|_1<(69/250)/(1-1/40000)$ by the Neumann series. Every normalized real $w$ has $w^TRp=1$. If the six spin readings all miss by at most $\epsilon$, reflection gives $1\le 2\cdot10^6\epsilon\|p\|_1$. Thus
$$
 \epsilon>\frac{13333}{7360000000}>\frac{181}{10^8}.
$$
Using clocks $31,32,33$ and their reflections $17,16,15$ gives $\epsilon>54/10^9$ already within the physical three-clock stencil and its reflection. These separations apply to the eight sampled time origins at each mass. Internal OpenAI Codex AI reviewer scope_review independently reconstructed the ordered rows, propagated the lift bounds and checked the two-clock and curvature tests, and derived and checked the reflection bounds.

### The Ward sign after imposing reflection on the physical stencil

On each of the three period-48 fields, average each real ordered plane at clock $j$ with the opposite spin and exchanged planes at $48-j$. Use the eight equally spaced origins at both clocks. By endpoint reversal this uses the original origin grid and its translate by $-j$ with equal weights. The exact time-translation-invariant vacuum has the same Ward columns under this average. On the three measured fields the two grids depend on $j$. Calculate $P$ from the projected $T,S$ rows at the native clock $16$, with the same nonnegative field weights $w_0,w_1,w_3$ of sum one in two independent histories.

For the projected full spin, physical convexity requires $p_-(15)-2p_-(16)+p_-(17)\ge0$. Each positive spectral atom contributes its weight at $16$ times $e^E+e^{-E}-2\ge0$. In parent order $(0,1,3)$ the [exact replay](check_ward_projected_stencil48.py) gives the following enclosures in units of $10^{-9}$, including the per-field fundamental lifts and solver errors.

| Mass | Parent 0 | Parent 1 | Parent 3 |
|---|---:|---:|---:|
| $-1/2592$ | $[-163,-162]$ | $[359,360]$ | $[323,324]$ |
| $1/2592$ | $[-163,-162]$ | $[355,356]$ | $[319,320]$ |

Consequently $w_0\le(9/4)w_1+2w_3$. At both masses the symmetric matrix of $10^{18}P$, formed by averaging the two orderings of $\det(T,S)$ for each field pair, strictly exceeds the following matrix entry by entry,
$$
 \begin{pmatrix}-2382&-43147&-24246\\-43147&596824&352875\\-24246&352875&214391\end{pmatrix}.
$$
Substitute the upper bound on $w_0$ in its three negative monomials. Since $w_1+w_3\ge4/13$,
$$
 10^{18}P>
 \begin{pmatrix}w_1&w_3\end{pmatrix}
 \begin{pmatrix}3124829/8&402617/2\\402617/2&107879\end{pmatrix}
 \begin{pmatrix}w_1\\w_3\end{pmatrix}
 \ge107879(w_1+w_3)^2\ge\frac{1726064}{169}>10200 .
$$
Thus at negative mass every convex mixture on this projected panel violates the three-clock spin inequality or the required sign $P<0$.

Now allow arbitrary real field weights of sum one. For each field take the three entries $p_-(17)$, $p_+(15)-2p_+(16)+p_+(17)$ and $p_-(15)-2p_-(16)+p_-(17)$. Each physical entry is nonnegative by the same spectral expansion. Put these field columns, multiplied by $10^7$, into $L$ and let $Q$ be the symmetric matrix of $10^{18}P$ above with its full interval enclosures. The replay gives, for both masses,
$$
 (L^{-T}QL^{-1})_{ik}>446,\qquad
 \|\mathbf1^T L^{-1}\|_\infty<638/1000 .
$$
Indeed for interval midpoint $A$ and radius $B$ of $L$ one has $\||A^{-1}|B\|_\infty<37/10000$ in the maximum row-sum norm. The inverse series bounds $|L^{-1}-A^{-1}|$ entrywise by $(I-|A^{-1}|B)^{-1}|A^{-1}|B|A^{-1}|$. Multiplying the resulting enclosures gives the two displayed inequalities. If $y=Lw$ has all three entries nonnegative, then $1=\mathbf1^TL^{-1}y\le(638/1000)\|y\|_1$, and
$$
 10^{18}P=y^TL^{-T}QL^{-1}y>446\|y\|_1^2\ge\frac{446}{(638/1000)^2}>1090.
$$
Hence these three native-stencil tests and the negative endpoint sign are incompatible even for signed normalized reweightings of the projected three-field panel. Internal OpenAI Codex reviewer scope_review derived both certificates from the [period-48 receipts][data48].

### The common 48-origin stencil on all three parents

At $m=-1/2592$ the [first two fields](ward_ordered_planes48.json.xz) and the [third field](ward_ordered_third48.json.xz) each have all 48 temporal origins at $15,16,17$. Take their native real ordered planes with their respective fundamental-lift bounds at $\beta=4\log48$. The independent all-lag replay on parent 3 agrees in both components of all $48\cdot3\cdot2\cdot4=1152$ native complex entries. These are pointwise tests on the saved fields.

With the same $L,Q$ and normalized real $w$ as above, the replay gives the following strict entrywise lower bound and enclosures,
$$
 L^{-T}QL^{-1}>
 \begin{pmatrix}911&2379&2299\\2379&1220&9630\\2299&9630&4936\end{pmatrix},
 \qquad
 1000\,\mathbf1^T L^{-1}\in[7,9]\times[199,201]\times[-746,-741].
$$
For $y=Lw\ge0$ the exact maximum-norm price already gives $10^{18}P>1639$. The negative third price yields the stronger bound. For $v=(9,201,0)^T/1000$ one has $1=\mathbf1^TL^{-1}y\le v^Ty$, and every entry of the displayed lower matrix exceeds the corresponding entry of $30000vv^T$. Hence
$$
 10^{18}P=y^TL^{-T}QL^{-1}y>30000(v^Ty)^2\ge30000 .
$$
Every signed normalized mixture of these three complete orbits therefore violates at least one native spin test or the required $P<0$. The [exact rational replay](check_ward_projected_stencil48.py) gives $10^{18}P>30459$ using the unrounded positive price components.

Li Botao, human operator. OpenAI Codex ran the simulations and derived the three-clock and six-clock bounds. Internal OpenAI Codex AI reviewer scope_review independently replayed the direct and split rows, the parent-0 payload comparison, both clock separations, and the single-history lower bound using all 24 ordered entries per spin and clock. [Exact interval replay][check]

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bbd6eed0788afefab3b4a2bd42dc1a7285d3b7ec
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[data]: ward_matched_clocks42.json.xz
[check]: check_ward_matched_large_clocks.py
[parents]: rhmc_ward_continued_fields.md
[strip]: ward_clock_strip.md
[pair]: physical_ward_secant_variance.md

[data48]: ward_matched_clocks48.json.xz
[lift]: check_ward_ordered_third48.py

[origin42]: ward_matched_parent_orbit42.json.xz
[orbitcheck]: check_ward_matched_parent_orbit.py
[planes]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/projected_planes.hpp
