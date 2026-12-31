# Short-distance errors and independent reconstructed states

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Two uses of the schedule

Suppose `x` tends to infinity, `r` stays positive and eventually
`log r = A − B x` for fixed `B > 0`. Set `u = 1 + log log x`,
`P = exp(u³)` and `e = exp(−u⁴)`.

* [ShortSchedule.short](SrbEnd.lean) takes explicit column bounds
  and errors of order `P^C e` in the local comparisons. With
  lattice facts and a chosen reconstruction it proves
  `FreeLimitLevel`, `FreeLimit` and `SectorFreeLimit`. The
  four-point errors are upper bounds on real parts.
* [ShortSchedule.lower](SrkLower.lean) takes a mixed two-point
  matrix with a nonsingular limit. The norm of the determinant of
  the Gram matrix is eventually greater than half the norm of the
  limiting determinant, simultaneously in every reconstruction
  space. [Arbitrarily large minors](SrkEnd.lean) yield an
  infinite-dimensional reconstructed space.
  [ShortSchedule.state_limit](SrsEnd.lean) also transfers linear
  independence directly from a comparison model given convergence
  of all mixed pairings, without a rate.

The hypotheses are [the scale and comparison data](SrbClaim.lean)
and, separately, [the minor data](SrkClaim.lean). The proofs do
not construct these data. The dimension result here concerns the
whole space. A statement about almost every sector needs a further
argument.

See the [proof guide](PROOF.md).

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error short.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error short.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
~~~

The first command checks sources and prepares the verifier. The second
builds and replays the proofs. The first pin belongs to the inherited
verification chain, the second to [eight more dependencies](../overlap_frame_columns_20261231/upstream.tsv).
These flags read the specified upstream inputs
from the indicated revisions. Digests remain mandatory. Local files
and predecessor verifiers are taken from the checkout.

Pass `--lean FILE` and repeated `--library DIR` for a separate installation.
`--replay-only DIR` accepts supplied proof objects, rebuilds the statement
support apart and replays the project in an empty kernel environment.
See [short.py](short.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
