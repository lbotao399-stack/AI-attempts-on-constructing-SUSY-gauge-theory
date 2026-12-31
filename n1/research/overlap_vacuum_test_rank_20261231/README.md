# Recognizing null labels with finitely many smooth vacuum tests

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## A finite test for the null space

Let `J` map the labels at filtration level `n` into a reference theory.
Assume its one-point functions vanish. Under the [reference
conditions](VfsClaim.lean), [VacuumTestsFree.select](VfsSelect.lean)
chooses **at most the rank of the map** `R.M.read ∘ J` compact smooth
profiles in one positive time window. Each profile has integral zero.
For every `V` the following are equivalent.

* The diagonal reflected two-point value of `J V` vanishes for each
  chosen profile.
* `J V` belongs to the original Euclidean null space.

The choice of profiles is independent of `V`. The [single-label
theorem](VfnEnd.lean) proves both directions for all profiles before
the finite reduction. The [proof guide](PROOF.md) explains why the
one-point condition matters.

## Application to the scaling argument

[VacuumTestsFree.count](VfsEnd.lean) supplies the kernel test in
[FixedTests](../overlap_schwinger_levels_20261231/LrfClaim.lean)
as soon as a reference and its label map satisfy `ModelsFree`.
This requires the implication from a null reference label to
membership of the original label in `freeNull`. The proof constructs
the finite list and proves the claim for its **sum** of diagonal
forms. It does not construct the physical reference, prove that
implication, or compare the normalized interacting moments with the
reference. No score change is proposed.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error separate.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error separate.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [separate.py](separate.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
