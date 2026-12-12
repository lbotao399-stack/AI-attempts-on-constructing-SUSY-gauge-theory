# Independent review of the complete Wilson curvature extension

12 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root`.
Author reviewed: ChatGPT GPT-6 Astra Pro, `/root/majorana_progress`.
Issues #270 and #16; task `november-majorana-source-pressure-20261201`.
This is a distinct-agent, same-model-family internal AI review.

**Verdict: accept the stated ultraviolet extension as a research result.**
No scientific grade, milestone status, or score change is requested.
The reviewed proof is
[`wilson_uncapped_current_products_dec12.md`](wilson_uncapped_current_products_dec12.md),
Git blob `10ce165a1c59adb9038ec00e7135174485b76652`.
The exact checker is blob `6dc309b05b08fa1b0f01ea04cbe7e89b02f20cd8`;
its deterministic receipt is blob `aca7e70758898312f02194b0b4425bf835171f2a`.
The input manifest is blob `d059e1be669c9a182a4082b4f940dd4500704f47`.

## 1. Source and domain review

The reviewer read the complete proposed note and checker, the original
simultaneous estimate and Ward Sections 4--5, the signed comparison,
the complete source-moment supplier, and the chessboard tail proof.
The pure-gauge comparison and one-Majorana transfer are inherited
inputs, not new claims of this packet. The seven project source pins
in the manifest were checked against the immutable tree at
`64c71169bc8e64d511c79e6a0814c296cbf57b78` and their local file bytes.
The donor's actual `WilsonFrame`, `lap_factor`, `lap_nonneg`, and
`diff_skew` declarations were retrieved and read at
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`, blob
`db71bd3e8cf38dc64154e75552717e434acbc64d`.
No new Lean build was performed.

The new claim is restricted to fixed positive `b,B`,
`b log N <= beta <= B log N`, even periods sufficiently large,
`q=c/beta`, `-q<=m<=1/2592`, and `m->0`, with the exact inherited
constant `c`. When the original admissible period condition `3|N`
is also imposed, this is the subsequence `6|N`. The proof does not
extend the new seam estimate to the entire older `beta<=BN^2` range.
Every source estimate uses the original normalized signed theory.

## 2. New two-cut estimate

The comparison mass profile is unchanged when a real spin seam is
moved: the internal tile graph has no winding cycle. The same fact
holds for auxiliary unit phases. It preserves the full positive
Hermitian lower bound of the comparison matrix. The phases occur
only in the determinant interpolation; the physical endpoint
Pfaffians retain their original orientation.

For exponent `q/32`, the weighted hopping perturbation is bounded by
`8q/(32-q)<=q/2`. Two separated cuts have row-support distance at
least `N/2-1`. Each complete inverse restricted between these row
supports has norm bounded by

\[
\frac2q\exp\!\left[-\frac q{32}\left(\frac N2-1\right)\right].
\]

The first cut derivative has norm at most one, its supporting
two-slice space has dimension `24N^3`, and the mixed matrix derivative
is zero. The full inverse remains in the trace. Thus the mixed
logarithmic determinant derivative costs
`24N^3*(2/q)^2=96N^3/q^2`, with two copies of the distance exponential.
Moving one phase to the other cut identifies this mixed derivative
with the ordinary second derivative. Charge transposition makes
the first derivative at zero vanish. The integral from zero to `pi`
costs `pi^2/2`, and passage from determinant to the positive endpoint
Pfaffian costs another factor `1/2`. Three spatial seams give exactly
the coefficient `72 pi^2` in equation (9) of the note.

The logarithmic upper coupling bound makes this error smaller than
every fixed inverse power of `N`. This conclusion would fail as an
inference from the displayed estimate alone if the stated upper
coupling bound were removed.

## 3. Original curvature and source moments

For a common event, comparison with the all-antiperiodic signed
measure adds at most twice the rare-tile probability. This follows
from `P_*-P_m>=0`, its support on the bad event, and
`0<Z_m/Z_*<=1`; it requires no positivity of the original pointwise
Pfaffian. Changing the comparison seam then costs `exp(2E_N)` after
normalization. Integrating the inherited plaquette tail gives the
factor `theta/(1/2-theta)` exactly. At `theta=1/4`, convexity and the
four original clover leaves give equation (16).

Holder's inequality uses the actual correlated clovers. Maximizing
`x^(ps) exp(-x^2/8)` at `x^2=4ps` verifies equation (17), including
coincident lattice centers. Maximizing `x^s exp(-x^2/(16s))` at
`x^2=8s^2` verifies the tail constant in equation (18).
The scalar cutoff in that estimate is only a decomposition inside
the proof: both pieces are retained, and the resulting reading is
the full original polynomial.

The inverse-entry difference has the inherited bounded pointwise
envelope and `L^1` error `T^(-1/8)`, hence `L^2` error `T^(-1/16)`.
The new curvature moments permit Cauchy--Schwarz against every fixed
curvature degree. On the exceptional event the complete cofactor
bound is used before integration; it produces
`beta^(s/2+n/4) N^4 exp(-L^4)` with the original denominator. No
singular target inverse is substituted. The errors fit the original
`R^(s+2) T^(-1/128)+R^(-P)` envelope, and the same reasoning covers
the differentiated transport coefficients with their explicit
occurrence count.

## 4. Ward scope and exact replay

The original simultaneous Ward proof required at most one external
clover because a gluino variation creates one additional clover.
The new complete moment bound removes that restriction for every
fixed number of elementary separated external fields. Near a single
external center only one contraction with the current is singular;
all other external centers remain separated. The inherited discrete
summation-by-parts proof therefore supplies the same collision
contacts. The finite Ward identity retains the complete combined
breaking polynomial, including its mass, force, and cubic terms.

The reviewer independently ran

```sh
python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_uncapped_current_products_dec12.py
```

It exited zero. Both exact `48 by 48` fixtures passed, retaining all
four spinor and three color coordinates, all spatial Wilson terms,
noncommuting links, and nonconstant site masses. The replay checks
the full inverse, charge transposition, moving-cut similarity,
the zero first derivative at the real phase, and equality of the
ordinary and separated-cut second derivatives. This is an algebraic
fixture, not an admitted four-dimensional physical torus and not a
numerical verification of uniform gauge-integral bounds.

The accepted extension remains on the stated short-distance scale.
It supplies neither interacting critical-mass calibration nor
physical-scale source normalization. A coincident external composite,
multiple current collisions, and their renormalization require
additional analysis. The actual critical trajectory and the
interacting continuum gates remain open.
