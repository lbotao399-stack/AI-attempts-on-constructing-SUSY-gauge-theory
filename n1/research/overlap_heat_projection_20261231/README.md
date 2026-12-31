# Heat limits and the exact sector variance

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## What the long-time limit gives

For a Poincaré representation with spectrum in the closed forward
cone, [HeatLimit.heat](ThtEnd.lean) proves strong convergence of the
original heat smears to the orthogonal projection onto **all**
translation-invariant vectors. The argument works with no spectral
gap. On a single vacuum line the limit is Ω⟨Ω,v⟩. In a mixture the
larger projection is essential.

[The exact variance formula](TexEnd.lean) identifies the variance of
a sector Gram entry with the squared norm of the projected two-field
vector minus the squared modulus of its mixed expectation. This holds
for every `Decomposes D` under the field laws and the forward spectrum
of the mixture. It uses the sector uniqueness already in `Decomposes`.
In particular the variance is independent of the chosen decomposition.

## Two ways to use this

* [At fixed heat times](ThrClaim.lean), compare the mixed four point
  readings with the heat translates of vectors in a reference
  representation. It suffices to bound them asymptotically from above
  at each fixed positive integer time. Give the overlaps with the
  reference vacuum and prove its uniqueness and forward spectrum.
  [The outer limit follows](ThrTime.lean). The [one-sided version](ThrUpper.lean)
  needs no convergence of the four point readings at fixed time.
* [On one decomposition](TcrEnd.lean), show that the centered squared
  errors on a basis tend to zero in mean. This is equivalent to
  `SmallVariance` for the mixture. The chosen decomposition may depend
  on the selection and the filtration level. [The conclusion](TrfApply.lean)
  covers every admissible decomposition.

Both routes keep the native normalization, the two point limits
and the free-null test. [The fixed-time route](TrfEnd.lean) restores
the sector input of the quarter-turn construction and proves the
conditional grid result for every selection. This does not supply
the physical comparison vectors or the scaling estimates, and does
not establish an unconditional continuum theory or mass gap. No
change to milestones is requested.

See the [proof guide](PROOF.md) for the estimate on translation
differences and the two uses of Fatou's lemma.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error heat.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error heat.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [heat.py](heat.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
