# Ward mass response on eight period-36 RHMC fields

Wilson–Majorana B08, [issue 107][issue]. Human operator Li Botao. OpenAI Codex ran the cluster campaign. The internal OpenAI Codex reviewer `scope_review` independently hashed all eight final HiRep fields, verified the Slurm and solver records, and calculated these enclosures.

The fields are trajectory 48 of the eight $36^4$ chains generated at $m=-1/2592$, $\beta=4\log 36$. At temporal separation 12, each field has four source origins $0,9,18,27$, each with the original spatially averaged clover source and spatially summed sink. All 32 mass-zero spatial floors exceed $1/100$. On the entire bare interval $|m|\le 1/2592$ the signed Pfaffian is positive on each open link ball of quaternion chord $2^{-90}$ about the exactly normalized stored field. [First four fields and proof of the ball bounds][first]

Within each ball take the normalized original density $e^{-\beta E}p_m$, where $E$ is the Wilson plaquette energy and $p_m$ is the oriented Majorana Pfaffian. Average the four source origins with equal weights. Differentiating the conditional mean of a projected row gives its mean valence derivative plus its covariance with $\tfrac12\operatorname{Re}\operatorname{Tr}D_m^{-1}$, where $D_m$ is the thermal Wilson operator. The degree-five propagator polynomial bounds the valence derivative. The same enclosures cover the point readings on the central fields. [Conditional covariance and derivative estimate][first]

Write $P$ for the supercurrent–mixing numerator and $\widehat\delta$ for the clover–mixing denominator in the original spin order. For the distinct-seed reading, choose an unordered pair of different seed indices uniformly from the 28 pairs, draw the two histories independently inside their selected balls, and symmetrize their order. For the independent-product reading each history chooses its own seed with probability $1/8$, including repeated seeds. In both cases form the quotient after averaging each determinant. The seed probabilities are fixed as $m$ varies. Conditioning the original ensemble on the whole union instead gives the balls their own mass-dependent partition weights.

| Sampling of the two seed indices | $10^{18}P$ | $10^{18}\widehat\delta$ | $10^{8}P/\widehat\delta$ | $10^{5}\,\partial_m(P/\widehat\delta)$ |
|---|---:|---:|---:|---:|
| Distinct seeds | $[-10513388,-10377921]$ | $[-29751748,-29333465]$ | $[35323055,35393169]$ | $[52799,54218]$ |
| Independent uniform seeds | $[-12242390,-12090734]$ | $[-34399244,-33929592]$ | $[35579884,35644055]$ | $[57301,58319]$ |

The table below compares two independent histories drawn from a single indicated ball with deletion of that ball from the distinct-seed reading. Each derivative interval holds across the entire mass cap. Removing seed 3 reverses the derivative sign.

| Seed index | Single-ball $\operatorname{sign}P,\operatorname{sign}\widehat\delta$ | Single-ball $10^{5}\,\partial_m(P/\widehat\delta)$ | Omitted-seed $10^{5}\,\partial_m(P/\widehat\delta)$ |
|---:|:---:|---:|---:|
| 0 | $-,-$ | $[1940063309,7059893123]$ | $[56345,57694]$ |
| 1 | $-,-$ | $[-275678,-268314]$ | $[44973,46420]$ |
| 2 | $-,-$ | $[-104452,-98404]$ | $[54338,55764]$ |
| 3 | $-,-$ | $[93266,93865]$ | $[-46047,-42313]$ |
| 4 | $+,+$ | $[-76972,-71950]$ | $[58035,59213]$ |
| 5 | $-,-$ | $[84919,86273]$ | $[48730,50214]$ |
| 6 | $+,-$ | $[-46256,-44364]$ | $[65614,66844]$ |
| 7 | $-,-$ | $[-2944,-902]$ | $[54838,56235]$ |

The exact replay averages the four polynomial coefficient arrays on each field at the common mass, includes the row and derivative residuals, and encloses the spin determinants on 64 closed subintervals of $-1\le2592m\le1$. Changing back to the bare-mass derivative multiplies the differentiated quotient by 2592. All 192 projected lower-endpoint enclosures intersect the corresponding independent direct solver intervals. The eight curve jobs in seed order were 6079412, 6079415, 6079413, 6079414, 6079876, 6079877, 6079878 and 6079880. Each completed with exit code zero.

Run `python3 -IB check_rhmc_ward_eight_valence.py` from this directory. The receipts contain hex solver intervals and checkpoint hashes. The physical endpoint sign and derivative of the unrestricted ensemble remain open. [Exact verifier][check] · [Seeds 0–3][original] · [Seed 4][fifth] · [Seeds 5–7][extra]

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[first]: rhmc_ward_valence_curve.md
[check]: check_rhmc_ward_eight_valence.py
[original]: rhmc_ward_valence_curve.json.xz
[fifth]: rhmc_ward_rank_one_field.json.xz
[extra]: rhmc_ward_eight_valence_extra.json.xz
