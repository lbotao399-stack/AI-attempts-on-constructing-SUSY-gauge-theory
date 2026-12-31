# Infinite even and odd subspaces of the sectors

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## The dimension assertion

Under `ChargeLaws`, if any `Q α` is nonzero, **both** eigenspaces
of the central Lorentz element `−1` have infinite dimension.
[ParitySectors.infinite](PsnEnd.lean) uses neither a unique vacuum
nor field data. It requires no lower bound on a determinant.

The [field criterion](PsfSource.lean) uses injectivity and the
nonzero source `T.F` to give a nonzero charge. In particular
`SYM T` suffices. [ParitySectors.sectors](PsfEnd.lean) applies
this in almost every sector for each selection with zero energy
and each decomposition, under `CurrentMultiplet` and
`FieldsInSectors`. This proves the dimension assertion of
[Schedule sectors, Theorem 5](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md)
under the stated hypotheses.

## Selections

[ParitySectors.graded](PsmEnd.lean) shows that adding the two
infinite-dimension assertions to `StrongLimit` leaves it equivalent
to the old statement. The same selected family and readings work.
[The other two results](PsmEnd.lean) give a column criterion for
this stronger conclusion and a route from the short-distance
bounds to [the sector statement](PsfClaim.lean). The latter keeps
the lattice facts, choice, current multiplet, field equations and
the zero-energy condition. The physical assumptions, including
the required comparisons, remain to be proved.

See the [proof guide](PROOF.md).

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error parities.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error parities.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [parities.py](parities.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
