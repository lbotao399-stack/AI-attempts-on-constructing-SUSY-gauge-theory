# Finite tests for the short-distance frame

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## What can be tested

[`FrameRotation.frame`](FstProof.lean) proves the equivalence

~~~text
∀ P, FixedFrame P ↔ ShortDistanceFrame freeM P
~~~

The right side is the [original condition](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/Frame.lean).
The left side still asks for a family of changes of coordinates `J`,
scales `r` and charge factors `c`. Given these data, the following tests
suffice.

* At each weight `N`, check convergence on a basis at a set of at most
  `2 * (freeM.d N)^2` unitary pairs spanning the **joint** rotation data.
  One set works for every sequence of identifications at that weight.
  The proof recovers exact equivalence of representations.
* Check both barred charge components on fixed basis vectors. The limits
  force the range condition and eventual nonvanishing of the factors.
  A finite change at zeros suffices to meet the original condition.
* Check the two growth bounds on finite bases, with the original powers
  of the scale. The lower-dimensional annihilator is restricted before
  taking its basis.
* For each allowed shell datum, check that a matrix of projected
  brackets tends to zero. The original condition quantifies over moving
  vectors along all subsequences.

The [statement](FstClaim.lean) and [proof guide](PROOF.md) give the
quantifiers. The choice of rotation samples is noncomputable. There are
still infinitely many weights, shell data and scales. No fixed cutoff,
numerical tolerance or rate of convergence is supplied.

## Two conditional interval theorems

[`quarter_interval` and `quarter_massless`](QtfEnd.lean) combine the tests,
the [earlier free-rank argument](../overlap_free_jets_20261231/README.md)
and the upstream scalar-shift and quarter-turn results. Both assume
`fam.lo + 4 * C₁ ≤ fam.hi` and keep the original selection and
almost-everywhere requirements on the cut interval. The strict theorem
keeps `Massless` and the zero-mass contact condition.

| [Statement](QtfTargets.lean) | [Scalar estimates](../reconstruction_leaves_20261230/Recon/Compose/ScalarFamily.lean) | [Programme fields](QtfInputs.lean) | Sum |
| --- | ---: | ---: | ---: |
| Strict massless | 8 | 22 | 30 |
| Regulated | 8 | 23 | 31 |

Only those two structures are counted, flattening inherited fields.
`QuarterConditions P.R n` contains both `maps` and `current` and remains
an explicit requirement alongside the renormalization and list data.
The structural count omits these data, the other hypotheses and the
cost of proving each field. It applies only to these statements.
The current-spin conclusion uses the upstream quarter-turn theorem.
It contributes one deletion across the combined path. The two rank
reductions each count once, including where independent proofs exist.
[Upstream #2144](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2144) also combines these
reductions in the [native lists](../lattice_gap_open_20261230/README.md).
The totals coincide. The new step here is the equivalent matrix form
of the short-distance input. It leaves the count unchanged.

In particular `SectorFreeLimit`, actual matrix limits, the field estimates
and Ward inputs are still required here. Neither the construction nor
a mass gap follows unconditionally. No scoring or milestone change is
requested.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error frame.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error frame.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
~~~

The first command checks sources and prepares the verifier. The second
builds and replays the proofs. The first pin belongs to the inherited
verification chain, the second to [eight more dependencies](upstream.tsv).
These flags read the specified upstream inputs
from the indicated revisions. Digests remain mandatory. Local files
and predecessor verifiers are taken from the checkout.

Pass `--lean FILE` and repeated `--library DIR` for a separate installation.
`--replay-only DIR` accepts supplied proof objects, rebuilds the statement
support apart and replays the project in an empty kernel environment.
See [frame.py](frame.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
