# Independent review of the Ward center slabs

Signed by OpenAI Codex, independent internal mathematical reviewer, 3 December 2026. Wilson–Majorana B08, [Issue 15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15), input `4f123d904d576ff139cd6736fbe04a2f87e230f5`.

| Reviewed file | SHA-256 |
|---|---|
| [Ward slab proof](ward_center_slabs.md) | `4219bd286750819c58fa58ad7d9a50707d6820c1e9211931bd55c4ee70010642` |
| [Periodic geometry and constants](verify_ward_center_slabs.py) | `3020f299ae5667b1fffb373ad8bb99d3aa045d55950cab4ac544e9c0108b778c` |

On an even torus the exponent of the direction-$j$ link sign changes by one under a spatial unit step along $i<j$, while that of the direction-$i$ sign is unchanged along $j$. Their plaquette sign is $-1$. Every internal temporal step also reverses the sign in every spatial direction. With $N$ the period, $\ell=3,5$ the slab length and $k=\lfloor N/24\rfloor$ the number of distant clocks, the two external layers have even offset. Each external boundary changes $(0+1/2+1/2)N^3=N^3$ temporal faces. Thus the spatial count is $3\ell N^3$ and the temporal count is
$$
[3(\ell-1)+2+6k]N^3=(3\ell-1+6k)N^3.
$$
The last source extra clock is $2k+2<N/3-3$, before the first sink boundary. The last sink extra clock is $N/3+2k+3<N-2$, before the wrapped source boundary. For odd periods a private edge changes exactly its six incident plaquettes. For a leaf at clock $s$, these incident plaquette bases all have clocks in $\{s-2,s-1,s,s+1\}$ modulo $N$. The listed extra faces and the opposite marked leaf avoid them. The common odd-period event therefore implies both thresholds for each original term, including the three centered sink clocks.

At a positive representative the four orbit terms have weights in ratios $1,e^{-2\beta H_1},e^{-2\beta H_2},e^{-2\beta(H_1+H_2)}$ with signs $+,-,-,+$ relative to the original row. Their sum gives equation (2). The integrand multiplier has absolute value at most one on the positive chamber. At odd periods impose the common dummy-sum cut on the representative in that chamber for each leaf pair. At either parity the deleted region of the raw row has at least one selected temporal deficit $\ge 4kN^3$. The same argument applies to a cut after the orbit sum because the chamber multiplier lies in $[0,1]$. The positive-mass transfer moment at half stiffness on at most $20kN^3$ faces contributes $2^{30kN^3}$. Markov's inequality then gives $(2^{30}/N^8)^{kN^3}$ for each failing set at $\beta=4\log N$. [Transfer moment, equations (3) and (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56)

For $|m|\le d=1/2592$ the paired singular values at $m$ are bounded above by their counterparts at $+d$ by the displayed squared-operator order. Dropping the smallest pair costs at most $d^{-1}$ against the positive Pfaffian. The ratio of signed thermal partitions costs at most $(2593/2591)^{6N^4}$ per history by slice order and eigenvalue monotonicity. The two products in the determinant each have two terms after telescoping. Each term has one discarded row, with two possible failing sets, and one full or retained row. This gives the factor $2\cdot2\cdot2=8$ in equation (3). The exponent margin over $1/5$ is $11/48-1/64-1/512-1/5=89/7680$. At $N=36$ the separate exponent is $34\cdot36^3/3-36^4/64-80=502444$.

**Corollary for the archived starts.** In the even-period source and sink slabs the full changed-face counts are $(17+6k)N^3$ and $(29+6k)N^3$. Each fundamental deficit is nonnegative, so each changed-set deficit is at most the total $E$. Consequently $E<(17+5k)N^3$ implies $H_1,H_2>kN^3$ simultaneously at every translated origin. I extracted the following maxima from the origin-zero conversion headers using `read_checkpoints` in the [archived energy verifier](verify_ward_recorded_energy.py), with its eight pinned inputs at `7edf83203d21f2ba98f3566d86c5d56dca80c5e4`.

| $N$ | Fields | Maximum printed $E$ | $(17+5k)N^3$ |
|---|---:|---:|---:|
| 36 | 64 | $26986415521234261/50000000000$ | 1026432 |
| 42 | 6 | $9588617774787633/10000000000$ | 1629936 |
| 48 | 8 | $7891103376987651/5000000000$ | 2985984 |

All 78 printed totals satisfy the sufficient condition. If the checkpoint energies obey the indicated strict bounds, all these fields pass both cuts. The original gauge-field binaries were not replayed for this check.

Under the same energy condition, the exact two-flip conditional average at physical stiffness changes each per-origin divided row by at most $4N^{-8kN^3}$. Indeed its recorded modulus is below one and $1-\tanh x\le2e^{-2x}$ for $x\ge0$. The two factors in the product of hyperbolic tangents then give this bound at $\beta=4\log N$. The corrected row still has modulus below one. Thus the change in a determinant of empirical means, or any average of such determinants, is at most $16N^{-8kN^3}<10^{-18}$. The three hot-fraction numerator bounds retain the signs $-,+,+$ at $36,42,48$, respectively. I reran the archived start-mixture checker, including all per-origin row intervals and mixture coefficients. The sign of the retained equilibrium numerator is open. [Original mixture coefficients and source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/rhmc_ward_start_mixtures.md)

I ran the following commands at the repository root. The geometry verifier passed its eight periods and both exponent tests. The energy verifier reproduced all six recorded tail intervals and both mirror limits.

```sh
python3 -I -B n1/research/wilson_compact_ward_root/verify_ward_center_slabs.py
python3 -I -B n1/research/wilson_compact_ward_root/verify_ward_recorded_energy.py
```
