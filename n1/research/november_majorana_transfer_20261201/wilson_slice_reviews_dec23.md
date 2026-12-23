# Review of the local Wilson frame and thermal source limits

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana, november-majorana-source-pressure-20261201.
Li Botao, human operator. OpenAI Codex GPT-6 /root, author and
recorder. All separate reviewers below used OpenAI Codex
GPT-6 Luna in this workspace. These are internal AI reviews.
Input **825c5fbbd6a0b18abe2360c1a7fb308fbb7aeab9**.

## Technical reviews

* /root/wilson_slice_tech23 accepted the [rows](wilson_slice_rows_dec23.md),
  [spectrum](wilson_slice_spectrum_dec23.md) and
  [spatial terminal estimates](wilson_slice_terminal_dec23.md)
  at **bf7d99cf1de367acb44cdcaa0200d83a1d9a66bc**.
  The first review requested a single common initial segment
  for axial groups and gauge-invariant continuation for invariant
  fields. The second checked the midpoint estimate, the
  $N^{3/8}$ group cost and interpolation, and requested a
  ternary quotient $N/n$ and the growing-list bond count.
  The reviewer confirmed those corrections at the final pin.
  The prescribed density statement keeps a strip without
  sources at measured times and temporal links integrated.
* /root/wilson_local_technical23 accepted
  [local (1)](wilson_slice_local_dec23.md) at
  **8d316180969490009d66e99c4423d7c06686c669** using the
  cited ordered slice and odd spectral theorems. The reviewer
  checked the Gaussian support, weighted error in both orders,
  absence of a constant color vector, the two opposite energy
  signs and the uniform first-factor restriction in every
  positive Hermite degree. The small-band estimate has the
  two stated successive limits. The same reviewer checked
  [reflection](wilson_slice_reflection_dec23.md) at
  **c5ce9b83aaf490bfcc0232f4efd075538dee080a** using the
  separate limit theorem. The face variance, determinant,
  nonzero total spectral weight, bounded volume-first result
  and rank-one reflected matrix passed within their scope.
* /root/wilson_slice_limits_tech23 accepted
  [pressure](wilson_slice_pressure_dec23.md) and
  [limits](wilson_slice_limits_dec23.md) at
  **731cf394a20c93b56c0a39ae81a074ba0115f5ca** conditional
  on local (1) and the stated exact equation self-subtraction.
  The review covered the slab repetition in the actual
  thermal trace, moment tilt, scalar centering, unequal
  exponents, coincident times and larger-radius tail.
  At **701479a522053b76fb6b64b4bc999a7d4beb61bf** the author
  displayed the requested intermediate projection inequality
  in pressure §2. This last exposition change was made after
  the review.

## Independent scientific scope

At **1043886c0bfc3ebacfba21ce02affa61efc86b38**,
  /root/wilson_slice_scope23 read the packet and active
  catalog and reran the new checker. The review found a
  restricted supplier for local and transported Wilson
  rows. B08.5 lacks the tuned mass and soft-term identification.
  C14 and C18 lack full physical-source and induction estimates.
  D01–D04 retain the complete renormalized test family and
  common interacting trajectory. D02.1 has already been
  credited. D06–D07 concern the full four-space hierarchy,
  including spacetime transformation of its tensor fields.
  D10 and D12 still require the complete physical volume
  limit and its extremal physical sector. E10 still needs
  the gauge equation and arbitrary renormalized composites.
  The restricted reflection quotient has only the vacuum.
  No parent completion or additional grade was requested.

## Replays

The author ran the following at the scientific checkout,
from this directory. The scope reviewer independently
reproduced the first result.

| Command | Checks |
|---|---:|
| python3 -I -B check_wilson_slice_dec23.py | 624899 in 36 groups |
| python3 -I -B check_wilson_thermal_grid_dec20.py | 140499 |
| python3 -I -B check_wilson_marked_paths_dec23.py | 59870 |
| python3 -I -B ../joint65_20261211/check_wilson_odd_spectrum_dec12.py | 7938 |
| python3 -I -B ../joint65_20261211/check_wilson_sheet_limit_dec12.py | 2665 |

The first draft of the new checker used ordinary division
on an integer branch of the right time allocation, failing
the exact exponent identity. It now uses rational arithmetic.
Both Ruff check and format check passed with caching disabled.
The [checker](check_wilson_slice_dec23.py) tests finite
identities and examples. Uniformity is an analytic assertion.
Next determine a normalized separated signal for the actual
current, including its two additional inverse powers of $a$,
and the relative Wilson Ward determinant at the same mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
