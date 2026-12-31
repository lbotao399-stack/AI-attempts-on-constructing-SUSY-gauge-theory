# Canonical sizes and the mean scaling limit

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Two-point data for the average

[MeanScaling.mean](MlvEnd.lean) proves `FreeLimitLevel` and `FreeLimit`
from the point, derivative and reflection hypotheses and a finite
matrix of two-point limits at every level for every selection.
The limiting form must satisfy [Counts](MlvClaim.lean), which
controls its null space. This part needs neither a chosen
reconstruction nor a four-point comparison.
[Local comparisons](MlvEnd.lean) with a centered reference suffice.

## Testing the coefficients

At each scale the input is a finite table of columns. Choose any
linear retractions onto the label filtration. [The matrix
criterion](MctEnd.lean) proves an equivalence with the original
`CanonicalSizeLevel`. Its tests have only countably many exponents
and finitely many entries at a given level and exponent.

[MeanScaling.column_mean and column_sectors](MtbEnd.lean) use
[these tables](MtbClaim.lean) in the Schwinger functions themselves.
With the lattice facts and a chosen reconstruction, adding the
ordered real four-point bounds to the local two-point comparisons
also gives `SectorFreeLimit`. The missing physical inputs include
the actual columns and comparisons and the reference implication
from a null label to a free null label.

See the [proof guide](PROOF.md).

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error columns.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error columns.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [columns.py](columns.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
