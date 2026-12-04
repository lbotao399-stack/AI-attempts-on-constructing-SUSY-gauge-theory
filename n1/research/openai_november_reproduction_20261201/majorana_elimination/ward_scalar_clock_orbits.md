# Eight source-time orbits cannot reproduce even a single scalar transfer channel

Wilson–Majorana B08, [issue 107][issue], input `35421b508e9ae8182743e93fdce9e1a68c4788c5`. Take lattice period $N=36$, bare mass $m=-1/2592$ and stiffness $\beta=4\log 36$. Average each clover reading over **all 36 source origins** of each of the [eight saved parent configurations][parents], with the original Wilson weights on its fundamental lifts. The variable below is the **separation** of the source and sink. Use the real reflected electric diagonal of a single temporal spin. The four-reading sign test uses separation 11; the physical centered difference uses separations 11 and 13.

Give the eight averaged configurations arbitrary real weights of sum one, with no bound on their absolute values. Compare the resulting readings with those of an arbitrary positive scalar transfer measure. The infimum of the largest absolute discrepancy over both choices obeys the following enclosures, in the original clover units multiplied by $10^{12}$.

| Temporal spin | Electric separations | Distance |
|---|---|---:|
| Negative | 10, 11, 12, 13, 15, 16, 18, 19 | $[58272,58330]$ |
| Positive | 6, 7, 8, 10, 11, 12, 15, 16 | $[6417,6435]$ |

For each displayed row, deleting **any one** of its eight separations permits an exact fit to arbitrary data on the other seven by a normalized signed mixture. The lower distance bound applies to the true vacuum-normalized reading, since [thermal transfer][transfer] makes its moments positive in each scalar channel. The upper endpoint compares with the entire positive scalar moment cone. The measured fields have positive Pfaffian orientation. Allowing signed field weights strengthens the exclusion.

### Distance calculation

Use trillionths as above, and let $X$ be the eight-by-eight matrix whose rows correspond to fields and columns to the listed separations $k$. Solve $Xp=-\mathbf1$. The [interval replay][check] certifies invertibility for every matrix in the measurement boxes. Indeed if $C$ is the midpoint matrix and $W$ its matrix of radii, put $V=|C^{-1}|W$ entrywise. The verified inequality $(I-V)^{-1}\ge0$ makes $V$ a strict contraction in the maximum norm with weights $(I-V)^{-1}\mathbf1$. Thus for $p_0=-C^{-1}\mathbf1$ one has
$$
 |p-p_0|\le (I-V)^{-1}V|p_0| .
$$
Every component stays nonzero. For the positive transfer node $q=e^{-E}$ with oriented energy $E$, the polynomial with coefficient $p_k$ at degree $k-\min k$ is strictly positive for $q>0$. To certify this, lower every coefficient to the lattice of multiples of $10^{-15}$ using the interval above; the resulting rational polynomial is positive at zero and has zero positive-axis roots by Sturm's theorem. The lowest displayed lag supplies the positive measure, so negative oriented energies are included.

The field mixtures fill precisely the hyperplane $yp=-1$. Every reading $z$ of a positive transfer measure has $zp\ge0$. Consequently
$$
 \|y-z\|_\infty\ge\frac{1}{\|p\|_1}.
$$
Choose $z=0$ and $y_k=-\operatorname{sgn}(p_k)/\|p\|_1$ to attain equality. For any seven prescribed readings, solve $yp=-1$ for the omitted coordinate and take the field weights $yX^{-1}$. Applying the enclosures on $p$ gives the two rows of the table.

### All separated clocks of each clover

Over separations 3 through 33, the maximum coordinate discrepancy on a **single** unmixed channel has the following lower bounds, retaining arbitrary normalized signed weights.

| Single channel | Negative spin | Positive spin |
|---|---:|---:|
| Electric | $73689/10^{12}$ | $73689/10^{12}$ |
| Magnetic | $1897/10^{12}$ | $1897/10^{12}$ |

On a positive transfer node each selected finite difference has the weight $q^k(q^h-1)^d/2^d$, with even degree $d$, stride $h$ and first separated lag $k$. The weights are nonnegative for every $q>0$ and their absolute clock coefficients sum to one. Build $X$ from eight such differences and solve the same interval system. This time $p$ is componentwise positive. Its combination of the eight differences has value $-1$ on every field, hence on every signed mixture of total weight one. It has nonnegative value on the physical measure. Expand back into the original clock coordinates. The sum of absolute combined coefficients is convex in the eight prices, hence its maximum on their uncertainty box occurs at one of its 256 vertices. Exact vertex evaluation gives the table. The exact differences, including the oppositely oriented tests for the two spins, are in the [replay][check].

### Cluster inputs

Three all-clock parent orbits and the four quarter-period origins on the other five parents were already available. Forty completed 16-core Slurm jobs supplied the 160 missing origins. Each returned origin contains both spins and all four ordered plane pairs at all 36 lags. The [archive][archive] contains the raw returns, job receipts and generating programs, with SHA-256 digest `67470ad78a70dec0acef89795a11e309a8f1dbeb1bbadbf7db54eb384847f105`. The replay checks every parent digest, job and origin, the four solver residuals, the ordered plane reconstruction against the direct Ward readings, and the fundamental-lift allowance before allowing signed weights. On each field the inherited bound costs less than $10^{-17}$ per coordinate. The distance enclosures include this allowance and the solver errors. The integrated four-current comparison remains open.

Human operator Li Botao. OpenAI Codex ran the cluster measurements and derived the signed-mixture certificates. Internal OpenAI Codex reviewer scope_review independently read back the archived returns, verified the two eight-clock polynomial signs by Bernstein subdivision, and supplied the 256-vertex refinement.

[check]: check_ward_scalar_clock_orbits.py
[archive]: ward_scalar_clock_orbits36.json.xz
[parents]: rhmc_ward_continued_fields.md
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[transfer]: ward_matrix_moments.md

## Full-source Wronskian at the fixed negative mass

For each field and spin, sum the four ordered real electric and magnetic plane entries at separation $j$ to recover $p_\sigma(j)$. Include the lift allowance $4/10^{17}$ on this sum. On all 36 origins of each of the same eight fields form $-2[p_+(j)\partial p_-(j)+p_-(j)\partial p_+(j)]$ with the two factors on different histories and the original centered unit difference $\partial$. Averaging over the 56 ordered distinct pairs, or over the 64 ordered pairs including coincident fields, gives the following enclosures for the empirical $W(j)$ in units of $10^{-18}$.

| Histories | $j=11$ | $j=12$ | $j=13$ |
|---|---:|---:|---:|
| Distinct | $[-203526850,-203521470]$ | $[-41836707,-41834019]$ | $[-8969983,-8968550]$ |
| With replacement | $[-243484582,-243479195]$ | $[-49964451,-49961759]$ | $[-11042686,-11041251]$ |

The original gauge-integrated $W(j)$ is strictly positive at each of these lags. Thus at $j=12$ the distinct-field estimate misses it by more than $41834019/10^{18}$. This precludes substituting the measured Wronskians in the [three-clock sign test (16)](physical_ward_secant_variance.md#a-three-clock-sign-test-at-the-fixed-negative-endpoint).

At just these three clocks a change of pair weights can restore a positive gap representation. On the symmetrized field pair $(0,2)$ the three enclosures admit, for every triple in the certified boxes,
$$
 W(j)=\sum_{\substack{q\in\{2,4,32\}\\\mathrm{gap\ nodes}}}c_q
                        \sinh[(18-j)\log q],\qquad j=11,12,13,
$$
where $10^{21}c_2\in[7823028,7849235]$, $10^{23}c_4\in[3067172,3119602]$ and $10^{29}c_{32}\in[11241174,11258939]$. These are the interval products with the exact inverse of the three displayed columns. They establish three-clock compatibility with positive gap weights.

On clocks 7 through 17, all nonnegative mixtures of the 36 symmetrized pairs, including all eight self-pairs, fail a necessary inequality. Write $U(j)=W(j)/(18-j)$. Each gap $v>0$ contributes a positive multiple of
$$
 \frac{\sinh[(18-j)v]}{18-j}=\frac12\int_{-v}^v e^{(18-j)y}\,dy.
$$
Hence for every real $q$ the original $q^2U(j)-2qU(j+1)+U(j+2)$ is nonnegative. Its integrand has the additional factor $(q-e^{-y})^2$. Add seven such inequalities with the following positive integer weights.

| $j$ | $q$ | Weight |
|---:|---:|---:|
| 7 | $1/3$ | 1 |
| 10 | $7/24$ | 6 |
| 10 | $1/3$ | 22 |
| 12 | $1/4$ | 49 |
| 13 | $7/24$ | 163 |
| 14 | $7/24$ | 125 |
| 15 | $7/24$ | 63 |

After collecting clock coefficients, their absolute sum is $199721/576$. Divide by this number. The largest empirical upper endpoint over all 36 pairs occurs on $(5,6)$ and is strictly below $-16715/10^{18}$. A convex combination satisfies the same upper bound. Consequently every such mixture differs from the physical $U$ by more than $16715/10^{18}$ at some clock in this interval. This is a deterministic bound for the saved field panel. The replay includes the covariant-solve and fundamental-lift errors. Internal OpenAI Codex reviewer `scope_review` calculated the pair weights and the separating inequality and checked the full source, normalization and field hashes. [Rational interval replay][check]

### Matched sea and valence endpoints after 14 updates

For each of the eight parents use the [matched runs](ward_origin_poles.md) at bare masses $-1/2592$ and $1/2592$. The update seed is shared across masses for each parent. At either mass, 110 of the 112 proposals were accepted. Use all 36 source origins per descendant, both temporal spins and all four ordered clover pairs. The full-orbit equal-weight representative readings in units of $10^{-18}$ are

| Mass | Histories | $W(11)$ | $W(12)$ | $W(13)$ |
|---|---|---:|---:|---:|
| $-1/2592$ | 56 distinct | $[-225896020,-225890697]$ | $[-42685161,-42682546]$ | $[-8372577,-8371198]$ |
| $-1/2592$ | 64 with replacement | $[-266086759,-266081430]$ | $[-50223502,-50220885]$ | $[-10158115,-10156736]$ |
| $1/2592$ | 56 distinct | $[-223145918,-223140921]$ | $[-42137663,-42135211]$ | $[-8257929,-8256637]$ |
| $1/2592$ | 64 with replacement | $[-262852970,-262847966]$ | $[-49583780,-49581325]$ | $[-10020017,-10018724]$ |

Enlarging every real ordered entry independently by $95843/10^{12}$ on each side preserves all twelve negative signs. This gives a sufficient tolerance for a future comparison of these particular fundamental representatives with their Wilson-weighted lifts. The actual lift correction on these descendants and the error of sampling the signed vacuum are open.

The [compressed records](ward_matched_full_clocks36.json.xz) retain the five required lags, both solver checks, direct Ward rows and whole-return hashes. The [replay](check_ward_matched_full_clocks.py) matches all 16 field headers to the preceding packet, checks the overlap with the 128 previously archived solves, and reconstructs all 576 source-origin readings. Its optional `--receipts` argument compares the compact packet with the full Slurm return files and their compressed and uncompressed digests. Internal OpenAI Codex reviewer `scope_review` independently read the full returns and derived the stated perturbation tolerance.
