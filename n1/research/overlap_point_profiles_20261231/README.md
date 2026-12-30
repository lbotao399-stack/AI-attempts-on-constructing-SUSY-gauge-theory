# Euclidean point probes for sector scaling

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Result

[PointProfiles.sectors](PscEnd.lean) derives the original
`SectorFreeLimit` from `LatticeFacts`, `Chosen` and an estimate on two
finite sums of **Euclidean point functions** at each selection.
The [input](PmtClaim.lean) makes no reference to a real-time field, a
sector decomposition, a spectral measure or a reconstructed Hilbert
space. The [transfer theorem](PfEnd.lean) constructs the real-time
Schwartz profiles and proves the equality and inequality needed by
the [mixed moment argument](../overlap_sector_moments_20261231/README.md).

* [Sites and weights](PstClaim.lean) have positive times. Each row of
  coefficients sums to zero. Each dilation is unnormalized, so every
  field contributes a factor of `r⁴`.
* [The two sums](PtwoClaim.lean) use the same sites and coefficients.
  The second moment uses one row. Squaring the sum of two-field
  vectors couples every row to every other row.
* Fix a dimension cutoff. The two-point matrices must converge to a
  form whose diagonal zeros are free-null. Given an error tolerance
  for one matrix entry, choose a positive separation, then take the
  short-distance limit. Only an eventual upper bound is needed for the
  four-point sum. Canonical size is still required.

[PointInputs](PrsData.lean) asks for these readings for any point
functions witnessing the original ordered words. [The return
map](PrsReturn.lean) restores the quarter-turn inputs.
[Both interval theorems](PrsEnd.lean) retain the other lattice,
contact, mass and coupling hypotheses.

## Scope

The calculations use strictly ordered times. No assumption of a
one-dimensional vacuum space is made for the mixture. The comparison
with a reference on a single vacuum line is [optional](PmtEnd.lean).

The point estimates remain open. The [short-distance theorem for
smooth profiles](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L124-L130)
does not by itself justify point evaluation or a uniform limit through
concentrating profiles. This contribution gives a conditional criterion
and the point identities needed to integrate smooth packets. It makes
no change to the milestones and proves no unconditional mass gap.

See the [proof guide](PROOF.md) for the field order and the role of
the invariant projection.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error points.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error points.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [points.py](points.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
