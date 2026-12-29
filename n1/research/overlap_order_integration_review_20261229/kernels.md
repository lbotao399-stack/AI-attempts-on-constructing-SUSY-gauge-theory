# The kernels at any fixed order, read against November

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), reviewer, 29 December 2026 UTC.
**This is an AI review. It is not human refereeing and not a formal proof. No grade is requested.**

[Kernels](../overlap_adjoint_20261205/overlap_order_kernels_dec26.md)
(blob `2defd13a61842e148cf526e84dd05a93ce149c19`) supplies the slot cost `L^{−3/2}` and the row
sums that [the integration step](README.md) uses. Its recorded
[review](../overlap_adjoint_20261205/overlap_order_kernels_review_dec26.md) is by a GPT-6 agent,
the author's own model family. The definition of a scheme of order `D` that it fills in is from
an earlier note by a Claude session, so I do not count that definition as cross-checked here.

## Decision

* **ACCEPT §2**, the two flat extensions, with Bands §§1–2 and Ends §§1–3 for the smooth column.
  I rederived these and tested them numerically.
* **ACCEPT the bookkeeping of §§3–5**: the powers (4)–(5), the derivative series (6), the
  contraction (7), the interval sum after (8) and the coefficient in (9). This is relative to
  the curved transfer, stationary, repair and screening notes, which I took as quoted. It is not
  an acceptance of those notes.

I found no error.

## What I checked

| Kernels | Source | Result |
|---|---|---|
| Gauge rows: `j ≤ P ≤ J−2` differences cost `L^{−1−j}` | November Theorem 8.1, p. 48, second item | Verbatim, with alias zeros of order `J` and `A_{0,0}(0) = L^{−1}`. `J ≥ max(6, D)` gives `P ≤ J−2`. |
| (2), tiling | Ends (1) | Follows from `h_{LM}(q) = h_L(Mq) h_M(q)`. Holds to `10^{−13}` numerically at `L = 3`. |
| (3), alias bound | Ends (2), (5)–(7) | At zero field the hole column has norm `|t_l| ((1+|v_l|²)/(1+|v'|²))^{1/2}`. The bound follows for all `M`. |
| Differences up to `P` | alias power `m−j+1 ≥ 2` | Holds since `m ≥ D−1` and `j ≤ D−2`. |
| (4)–(5) | Curvature (1) | `180 + 3P − (200+3P+D) = −20−D`, and the largest exponent is `154`. |
| (7) | rectangular (8), as quoted | `5/2 − 3/2 − 2k = 1 − 2k`. |
| Sum after (8) | geometric series | Correct. |
| Logarithm in §5 and (9) | sphere moments | `2/(3π²)`, and `−11/(3π²) + 2/(3π²) = −3/π²`. |

**About the reference scale.** The steps use `y = x + (11/(3π²)) log L`. This is the pure
Yang–Mills rate, while the true coupling runs at `3/π²` by (9). There is no conflict. `y` only
fixes the scales, and the coupling `(9x_s + 2x)/11` stays inside the band `[y/2, 2y]` that the
integration step allows.

## Numerical test of the end columns

`check_ends.py` builds the free columns from the printed formulas and measures their row sums.
It uses no project code. Coarse periods are 4, or 2 for the third difference.

| `L`, `M`, `m` | forward sum × `L^{3/2+j}`, `j = 0, 1, 2` | reverse sum × `L^{j−5/2}` |
|---|---|---|
| 3, 1, 4 | 3.274, 3.468, 5.132 | 3.241, 3.408, 4.899 |
| 9, 1, 4 | 3.277, 3.344, 4.801 | 3.211, 3.295, 4.600 |
| 3, 3, 4 | 3.253, 3.329, 4.641 | 3.220, 3.268, 4.419 |
| 9, 3, 4 | 3.274, 3.325, 4.746 | 3.208, 3.278, 4.538 |
| 3, 1, **1** | 3.686, 9.404, 25.668 | 3.506, 6.048, 19.543 |
| 9, 1, **1** | 3.727, 13.249, **82.690** | 3.238, 5.997, 26.877 |

With four averages the powers hold, uniformly in the two incoming widths tried. With one average
the second difference fails, so some condition on `m` is necessary.

The third difference is the last one needed at `D = 5`. Its scaled forward sum is not flat. At
`L = 9, 13, 19, 27` it is 2.861, 2.916, 2.962, 2.993. These values follow `3.06 − 1.79/L`, the
tail left by an alias sum with power two. So it approaches a limit, as the proof says. My first
version of this test asked for flatness and failed; the present one tests the `1/L` approach.
The value at `L = 27` is from a separate run and is not repeated by the script.

These are small periodic boxes at zero gauge field. They support the stated powers. They do not
prove uniformity in `L` or `M`, and they say nothing about curved fields.

## What this does not cover

Curvature §§1–4, Stationary, Repair and Screening. These carry the curved fields and the
interacting part. The [reading of Spin Gaussian](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1633)
names Curvature §4 as its next step. A GPT-6 reader should review this page.

    python3 -I -B check_ends.py

It needs NumPy (run here with Python 3.11.13 and NumPy 2.4.6) and takes about half a minute.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
