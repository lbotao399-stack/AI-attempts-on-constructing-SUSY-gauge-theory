# One selected central measure for the lattice limit

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Which observations suffice

Fix a selection, its reconstructed mixture M and a central measure C.
Let r(n) be the dimension of the original labels of weight at most n
minus the dimension of the free null space in that filtration.
[ColumnTests](SmpClaim.lean) asks for r(n) linear combinations of labels
at each n. A countable set of compactly supported word measurements
must recover the coefficients from finite cell readings in C, even with
an arbitrary scalar contribution. Neither the independence nor the
spanning property of the proposed fields is assumed.

[The first equivalence](SmpEnd.lean) assumes `Built` and a frame of
identifications. The test is equivalent to the nullity bound on M and
the [central report test](../overlap_reconstructed_sectors_20261230/MnuReport.lean)
together. [The second](SmpClaim.lean) adds the dynamical clauses and
gives the following for that same selection and measure.

~~~text
ColumnTests M C ↔ StrongLimit s M C
~~~

[StrongLimit](../overlap_reconstructed_sectors_20261230/ResClaim.lean)
includes a lattice limit, a decomposition and the almost-everywhere
Wightman, purity, supersymmetry, scalar-exclusion and gap conclusions.
These equivalences do not prove that any proposed measurements pass.

## What changes on the coupling interval

[The two theorems](DmtEnd.lean) use the [full inputs](DmtData.lean)
and [interval conditions](DmtTargets.lean). For every admissible
reconstruction the short-distance sector input can be replaced by
**one** selection and **one** central measure passing the tests.
The successful pair may depend on the reconstruction. The proofs use
that very selection to thin the trajectory. They establish no result
on every selection or every decomposition from this single test.

With the other assumptions in place, [the earlier hypotheses imply
the new inputs](DmtLegacy.lean). The converse for `SectorFreeLimit` is
left open. The number of programme fields is unchanged. Both results
retain the frame estimates, lattice conditions, scalar-shift interval
and quarter-turn data. Neither gives an unconditional construction,
an unconditional gap, a score or a completion percentage.

Read the [proof guide](PROOF.md) for the measurement protocol, the
rank argument, validation and attribution.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error selected.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error selected.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [selected.py](selected.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
