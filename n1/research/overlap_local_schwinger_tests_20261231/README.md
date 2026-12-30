# Local Schwinger tests on an arbitrary open set

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Which tests are needed

Choose any nonempty open set `O` within a positive time window,
and any finite derivative order `d`. The test profiles have support
in `O`, integral zero and Schwartz seminorms of orders `(0,j)` at
most one for every `j ≤ d`.

[LocalVacuumTests.all_tests](LvtEnd.lean) proves that vanishing of
the diagonal reflected two-point function on **all** the zero-integral
probes supported in `O` is equivalent to vanishing in all positive
time windows. Only the point clauses and a reconstruction are needed
for this equivalence. [Bounded detection](LvbEnd.lean) then chooses
a finite family with the bounds above. With the centered reference
hypotheses its summed form has precisely the kernel of the reference
label map after reconstruction. The family size is at most the rank
of this map.

## Return to the lattice statement

[LocalLimits](LvlClaim.lean) asks for comparisons at the chosen
level. For each basis pair and each admissible probe, the complex
two-point value converges. For each ordered pair of admissible
probes, the real four-point value obeys an eventual upper comparison
at every fixed integer increment of the displacement. No rate
uniform in the probes or increments is assumed.

[LocalVacuumTests.local_sectors](LvlEnd.lean) gives the original
`SectorFreeLimit` under the lattice facts and choice of reconstruction.
[LocalInputs](LvrData.lean) puts the hypothesis directly on selections.
[The return map](LvrReturn.lean) and [both interval
theorems](LvrEnd.lean) keep the other physical inputs. In particular
this does not construct the comparison theory, prove its free-null
implication, supply the short-distance estimates, or prove the
unconditional mass gap. No scoring change is proposed.

See the [proof guide](PROOF.md) for the localization and finite sums.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error local_tests.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error local_tests.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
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
See [local_tests.py](local_tests.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
