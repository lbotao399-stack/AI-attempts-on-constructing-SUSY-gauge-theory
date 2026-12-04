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
