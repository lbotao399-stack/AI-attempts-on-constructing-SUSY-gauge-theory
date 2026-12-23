# Review of the local overlap frame and its physical singular bands

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap, overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root, author and recorder, 23 December 2026 UTC.
The separate reviewers used GPT-6 Luna inside Codex. These
are internal AI reviews. The [target](overlap_slice_target_dec23.md)
uses research input **825c5fbbd6a0b18abe2360c1a7fb308fbb7aeab9**.

## 1. Technical reviews

* /root/overlap_local_gaussian23 accepted the [open
  comparison](overlap_slice_gaussian_dec23.md) at
  **b4c6b23a6933adc0ffba51caefe693bdcc4cbe58**. The
  review checked the curl lower bound from the two private
  bonds, conditional two-dimensional small-ball estimate,
  triangular differential of Gram–Schmidt, Lipschitz
  concentration, seam costs, crossing actions, projection
  rank comparison and both radial moments. The exponential
  failure probability there refers to the pure open law.
  [Projection (1)–(2)](overlap_slice_projection_dec23.md)
  uses a different rate for the original sea, with a separate
  source estimate on the smaller volume range.
* /root/overlap_slice_series23 accepted [the projection](overlap_slice_projection_dec23.md)
  and [the series](overlap_slice_series_dec23.md) at
  **e7c14ad2d940d62930ceba09cd668699c93b03da**. This includes
  the original positive exponent and mixed sign, the
  $\beta^{-1/120}$ two-end estimate and the exceptional-set
  cost $\exp(C_R\beta^{41/80})$. The action, inserted fields
  and denominator all use the same positive mass. At zero
  the undivided balanced calculation, the qualified two-row
  estimate and the relative reduction were checked separately.
  The same reviewer accepted [the limits](overlap_slice_limits_dec23.md)
  at **e62b1a97125682ca6178426bdb5a7aa0e5ab4912**. The
  review checked the conversion to field order, radial
  determinant, Fourier exponent, fixed-link variation
  convergence, graph variation cost, spinor rotations and
  positive-time approximants. The latter estimate is for
  the stated positive window.

## 2. Scope and replays

At **a9f0e794070a83ccc38cfe2f2fc3d5a2d1a9709b**,
  /root/overlap_slice_scope23 independently accepted the
  restricted four-covector result with the cited analytic
  inputs and replayed the [new finite checks](check_overlap_slice_dec23.py).
  In particular there is no absolute bound in (6) of the
  series on the remaining norm in massless vacuum units.
  C14 and C18 still need infrared integrability and the
  normalized induction. D01 and D02 still need the remaining
  opposite-chirality and saturated terms and the full
  physical sources. D04, D06, D07 and D10 require one full
  renormalized hierarchy with its transformation laws,
  physical scale, volume limits and reflected forms.
  The spinors treated here have a rank-one reflected
  quotient after inclusion of the empty word. E10 retains
  both renormalized equations and their arbitrary composite
  contacts. No endpoint or grade change follows.

The author ran these commands from this directory. The
first count also agrees with the scope review.

| Command | Passing checks |
|---|---:|
| python3 -I -B check_overlap_slice_dec23.py | 63963 in 36 groups |
| python3 -I -B check_overlap_massless_dec23.py | 28211 |
| python3 -I -B check_overlap_thermal_rows_dec23.py | 95146 |
| python3 -I -B check_overlap_radial_dec23.py | 23459 |
| python3 -I -B ../joint65_20261211/check_creutz_response_dec12.py | 194046 |

Ruff check and format check passed with caching disabled.
These counts concern finite calculations. The next
massless estimate is an absolute integrated bound for the
retained low polynomial, including the four-tag coefficient
on a quartet kernel, divided by the original vacuum.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
