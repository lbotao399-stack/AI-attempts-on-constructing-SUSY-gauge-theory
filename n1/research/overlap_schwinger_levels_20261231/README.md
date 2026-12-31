# Derivative words, clustering and the exact Euclidean excess

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Results

[LevelReadings.mixture](LchEnd.lean) identifies the variance of a
sector Gram entry at a fixed positive scale. Take the real four-slot
Schwinger sum, subtract the squared norm of the two-slot sum, and
separate the two blocks by increasing `d`. The difference converges to
the variance. Its infimum over `d > hi` is that same variance for **every**
admissible decomposition. The mixture can have more than one
translation-invariant vector.

[LevelReadings.cluster](LchCluster.lean) gives the clustering formula
when the reference theory has a unique vacuum. The limit then has no
excess. These conclusions concern the [original smooth
words](../overlap_schwinger_profiles_20261231/SorClaim.lean) and require
neither pointwise scaling estimates nor a spectral gap.

[LevelReadings.expansion](LvcEnd.lean) expands every slot of a
strictly time-ordered word into the multi-index components at that
level. In reflected slots, take the derivative **before** reflection.
[Pair and four-slot specializations](LvwEnd.lean) and
[canonical size](LvmEnd.lean) give a new sufficient condition for
the original `SectorFreeLimit`.

## What the comparison still assumes

[FixedTests](LrfClaim.lean) takes a reference, a map on the finite
label space, a list of probes and the corresponding free-null kernel
test. The two-slot matrices converge to their reference values. At
each fixed positive integer increment of the block shift the real
four-slot sum must satisfy an eventual upper comparison. The
[sector theorem](LrfEnd.lean) uses clustering only in the reference.

The level sizes, the reference data, its kernel condition and the
physical comparison estimates remain inputs. No simultaneous movement
of the scale and the displacement is required. No milestone change or
unconditional construction is claimed.

The [proof guide](PROOF.md) records the order of limits and the
reflected slot conventions.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error levels.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error levels.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [levels.py](levels.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
