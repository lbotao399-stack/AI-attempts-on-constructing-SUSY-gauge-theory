# Sector scaling from two and four point functions of the mixture

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Which part of the construction this proves

[SectorMoments.from_moments](HmtEnd.lean) proves the original
[SectorFreeLimit](../lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L429-L437)
for **every** admissible decomposition. The assumptions concern the
mixture alone. They consist of the field laws on the zero-energy branch
and [MixedMoments](HmtClaim.lean). The [chosen version](HmtEnd.lean)
obtains the field laws from the lattice facts and the chosen reconstruction.

For each selection on that branch and each filtered label space, supply
[one set of profiles and a matrix](HscClaim.lean). The matrix has to detect
every label outside the free null space on its diagonal quadratic form.
There are two short-distance inputs.

1. [Two fields](HcnClaim.lean). The mixed Gram matrix on one basis
   converges to this matrix.
2. [Four fields](HdtClaim.lean). For each pair of basis elements, form
   the **sum** of the adjoint-product vectors over the same profiles.
   At fixed positive integral time in scale units the squared norm of
   its heat translate has a limit. Those limits must approach the
   squared modulus of the corresponding two-field entry at large time.

The [variance estimate](HgmEnd.lean) is proved for the actual fields
and Schwartz functions, including the cross terms between profiles.
[Concentration](HcnEnd.lean) gives a subsequence common to the whole
finite-dimensional space before the exceptional set is removed.
[Scaling](HscEnd.lean) retains the exact dilation, zero integrals,
canonical size bounds and free null space of the original statement.

## Where this leaves the physical problem

[Both interval theorems](HrtEnd.lean) accept these mixed estimates in place
of sector scaling. They keep the quarter-turn assumptions, scalar-shift
hypotheses and all other lattice, field and Ward estimates. See the
[proof guide](PROOF.md) for the quantifiers and the field comparison.

The [sector argument, §6](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L484-L531)
motivates these statements. The present profiles are **real-time**
Schwartz functions. The [short-distance estimate](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L124-L130)
is stated for separated Euclidean smears. Constructing the profiles,
proving the rank test and transferring the estimates to these precise
two and four point expressions remain open here. The result is
conditional. It establishes neither an unconditional continuum theory
nor an unconditional mass gap and makes no change to milestones.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error moments.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error moments.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [moments.py](moments.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
