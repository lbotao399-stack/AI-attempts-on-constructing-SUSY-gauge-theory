# Independent review of the complete 512-slab thermal cubature

Issue #305, C14. I audited the two full-width radial receipts for the ordered thermal inverse-square coefficient $I$ defined in equation (1) of [the thermal angular coefficient](thermal_flat_continuum_coefficient.md). The SHA-256 digest in both job headers is `badc00517fc6ecf2c95de72b4ff134829dd11aa2d8dbdef4c93e954401b2fb0b`. I independently hashed [the range-capable emitter](thermal_coefficient_cubature.cpp) and obtained the same digest. The launcher compiles the bytes it hashes using `g++ -O3 -ffp-contract=off -std=c++17` with MPFR and GMP. The five-field rows use the full transverse interval as specified in [the range review](thermal_cubature_range_review.md).

| Slurm job | Radial indices, inclusive | SHA-256 of raw receipt |
|---|---|---|
| 6159654 | 0–255 | `9a199e88d481419b3bc2d6db3ebcf0ab2e27c9f51cd94b025ec6246722170fba` |
| 6159736 | 256–511 | `3ed8e7c70a6537169385ae9c1c8183ec8b484ad7aa8e5ff503c54ffcc37065af` |

Each receipt has one job header and 256 distinct radial labels. I verified that their union contains every integer from 0 through 511 exactly once, every row has mesh 512 and momentum cutoff 3, and every hexadecimal endpoint satisfies $0\leq\mathrm{lower}\leq\mathrm{upper}$. The operator reports exit status zero for both 256-core jobs and elapsed times 9,510 and 9,541 seconds. Those scheduling details are distinct from the row evidence.

For independent summation I parsed each hexadecimal mantissa into an integer and multiplied by its exact binary place value, using integer rational arithmetic throughout. In units of $2^{-52}$ the lower and upper sums are
$$
\begin{array}{c|rr}
\text{radial indices}&\text{lower}&\text{upper}\\
0\text{ through }255 &1469995273933572915&1517275909153991754\\
256\text{ through }511 &1924461383313024888&2043742594102639399\\ \hline
0\text{ through }511 &3394456657246597803&3561018503256631153
\end{array}
$$
The repository reducer, run separately on the two receipts, reproduced both totals. Hence
$$
\frac{3394456657246597803}{4503599627370496}\le I\le
\frac{3561018503256631153}{4503599627370496}.
$$

I independently summed the 256 coarser rows of job 6159386. The SHA-256 digest of that receipt, identical to the repository copy, is `a88ef3d6070e4a4d6bb8549ba1b31b4c3809ded2a42c152ba5ff4b13cdecec8d`. The bounds are $1657898527339834837/2251799813685248$ and $911627235784210421/1125899906842624$. At each of the 256 coarse radial indices the sum of the two finer radial intervals is contained in its coarse interval. The exact widths satisfy
$$
\begin{aligned}
\text{width at }256 &= 165355944228586005/2251799813685248,\\
\text{width at }512 &= 83280923005016675/2251799813685248,\\
\frac{\text{width at }512}{\text{width at }256}
 &=\frac{16656184601003335}{33071188845717201}.
\end{aligned}
$$
The ratio lies strictly between $5036/10000$ and $5037/10000$. This review certifies the complete mesh-512 enclosure at momentum cutoff 3.

Signed by OpenAI Codex, independent AI reviewer `/root/scope_review`.
