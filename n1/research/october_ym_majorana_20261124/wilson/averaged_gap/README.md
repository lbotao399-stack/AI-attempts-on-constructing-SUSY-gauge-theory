# The second Wilson–Majorana gap under the October gauge kernel

At bare mass $m=-1/2592$, let $L_2=D_1(U)+Q_2(V)^\dagger Q_2(V)$ be the original second lift. The intermediate field $V$ follows the outgoing October transition at stiffness $z=\beta\,\mathrm{penalty}$. The fixed fine field $U$ in the numerical runs is the seam-holonomy field of [PR 167, equations (2)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md). The two charged colors have periodic effective momenta and the neutral color has antiperiodic temporal momenta.

### Operator averaged before diagonalization

On the $144^4\to48^4\to16^4$ torus, the one-link adjoint mean is the ratio $I_3(z)/I_1(z)$ of modified Bessel functions, continued by zero at the origin. A pair of shortest paths contributes this ratio to the power of the number of links belonging to exactly one path. This integrates the gauge law exactly. Numerical diagonalization uses both sets of 81 aliases, 495 charged and 1,320 neutral momentum representatives. The smallest Hermitian eigenvalues below are rounded to nine decimal places. The largest retained eigenpair residual was below $5\,10^{-15}$. [Path integral and cell certificate](conditional_coarse_gap_review.md) · [Full numerical record](b08-flat144.json)

| $z$ | Minimum eigenvalue of the conditional Hermitian mean |
|---:|---:|
| 0 | 0.002948919 |
| 1 | 0.003618425 |
| 4 | 0.020493156 |
| 16 | 0.290767835 |
| 64 | 0.505436854 |

For every $z\ge4$ and flat fine holonomy, an exact Bloch estimate proves that the gap exceeds $1/72$ throughout the mass cap. For $0\le z\le3$ the charged constant on the PR thermal background gives an upper bound below $1/72$. [Proof at all momenta](flat_threshold.md) · [Rational certificate](certify_bloch_gap.py)

At Haar noise the charged constant has exact Rayleigh quotient $1/243-3/2591<1/72$. For every stiffness and flat fine connection the exact certificate gives a lower bound $173/2052000$ throughout the original mass cap. At Haar noise arbitrary fine fields satisfy the lower bound $47/263520$. For arbitrary fine fields at positive stiffness the [nearest-neighbor shell estimate](haar_minorization_review.md) gives a sufficient negative mass width with inverse-stiffness coefficient $64/137781$.

For the original Wilson-distributed fine field, all sufficiently large Wilson inverse couplings at fixed patch give the volume-independent bound $173/8208000$ on the mean Hermitian part throughout the same mass cap, uniformly in outgoing noise stiffness. The proof bounds the actual predictors on small-curvature patches and localizes the first lifted inverse on the complementary cells. [Wilson-law estimate](wilson_mean_gap.md)

Along $z=b\beta$ with fixed $b>0$, the weak-coupling lower limit of the smallest eigenvalue of the mean is at least $643/21600>1/72$. This holds under the pure Wilson law, the absolute bare Majorana Pfaffian, and the absolute joint two-block Pfaffian with the final gauge field integrated. A relative-entropy estimate controls both fine plaquettes and tagged outgoing-link errors. [Absolute Majorana-weighted mean](absolute_joint_mean.md)

### Operator diagonalized separately on each draw

On $36^4\to12^4\to4^4$, each draw samples all 216 internal links per second cell and averages the ordered adjoint transports along every shortest path. The matrix-free eigensolver targets the smallest Hermitian eigenvalue. The last column is a residual norm. The following decimals summarize the 12 observations per row.

| $z$ | Seed | Minimum | Mean | Maximum | Largest residual |
|---:|---:|---:|---:|---:|---:|
| [0](b08-sample36-z0.json) | 1670 | 0.001999206 | 0.002179719 | 0.002328708 | $5.78\,10^{-12}$ |
| [4](b08-sample36-z4.json) | 1671 | 0.015866460 | 0.016603150 | 0.017491968 | $5.18\,10^{-11}$ |
| [16](b08-sample36-z16.json) | 1672 | 0.240962270 | 0.244870782 | 0.249239365 | $2.03\,10^{-9}$ |

On Beijing A8, the same seed 1671 at $z=4$ gave the following two-pass Lanczos observations. Each residual was computed by applying the original operator to the reconstructed unit vector. The three draws use the same seed at different volumes. They supply one observation per volume. [Cluster receipts](b08-a8-replays.json)

| Fine side | Intermediate side | Final side | Lowest Ritz value | Direct residual |
|---:|---:|---:|---:|---:|
| 36 | 12 | 4 | 0.017422129246308645 | $3.49\,10^{-10}$ |
| 72 | 24 | 8 | 0.017087267665668367 | $1.18\,10^{-9}$ |
| 144 | 48 | 16 | 0.016980392534580533 | $1.33\,10^{-9}$ |

The independent NumPy conditional-mean replay on the $144^4$ fine torus covered all 495 charged and 1,320 neutral representatives at each of the five stiffnesses. The five minima agreed with the SciPy record to within $2.45\,10^{-15}$, including the recorded minimizing momenta. Both job checkpoints passed their CRC32 checks. [Mean replay](replay_mean_numpy.py) · [Sampled replay](numpy_lanczos.py)

At each fixed finite stiffness and $-1/2592\le m<0$, the local periodic witnesses give
$$
\lambda_{\min}(\operatorname{Re}L_2)\longrightarrow\frac{3m}{1+m},
\qquad s_{\min}(L_2)\longrightarrow0
$$
in probability as the torus grows. The second quantity is the least singular value. Separate local witnesses realize the two limits. Both extend to actual Wilson-distributed fine links. With both October kernels and the absolute joint Pfaffian, the same limits hold uniformly in the fixed final gauge field for fixed patches and stiffnesses satisfying the source branch hypotheses. The interacting signed Ward condition at logarithmic running remains open. [Flat fine field](rare_box_review.md) · [Wilson fine fields](wilson_rare_support_review.md) · [Full absolute joint density](joint_pfaffian_boxes.md)

### Replay

The local pilots used Python with NumPy 2.2.6 and SciPy 1.16.1. The exact cell certificate uses SymPy 1.14.0. The high-precision null-mode check uses mpmath 1.3.0. Each invocation below writes to a new output path or prints a check result.

```sh
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B certify_flat_cell.py
python3 -B certify_bloch_gap.py
python3 -B verify_rare_box.py
python3 -B check_sampling.py
python3 -B flat_gap.py --final-side 16 --output mean-144-replay.json
python3 -B sample_gap.py --final-side 4 --coupling 0 --samples 12 --seed 1670 --output sample-z0-replay.json
python3 -B sample_gap.py --final-side 4 --coupling 4 --samples 12 --seed 1671 --output sample-z4-replay.json
python3 -B sample_gap.py --final-side 4 --coupling 16 --samples 12 --seed 1672 --output sample-z16-replay.json
```
