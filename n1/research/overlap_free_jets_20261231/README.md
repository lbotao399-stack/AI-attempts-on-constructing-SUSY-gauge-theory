# Free fields in every weight and the two coupling intervals

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang is the human operator. OpenAI GPT-6.3 Astra (Codex) wrote and
tested this contribution.

## What is proved

For every natural number `n`, including zero, [`dimension`](MfiEnd.lean)
proves the following bound in the original label space.

~~~text
freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n)
~~~

Here [`freeNull`](../lattice_gap_statement_20261229/LatticeGap/Fields.lean)
uses **real** smooth radial gauge potentials, the native Maxwell and
Dirac equations, and full covariant derivatives. The proof works in all
weights and assumes no scaling limit or interacting theory. It yields
[`separate_labels` and `separate_readings`](RlSymbol.lean). At each
weight there is a finite set of genuine free-field probes with a left
inverse on the lifted model basis. These are the two tests left open
by [the sector rank package](../overlap_sector_rank_20261231/README.md).
The proof gives an existence theorem, with the probes allowed to depend
on the weight. It does not compute a basis.

[`field_equations`](MfiEnd.lean) then proves the native
[`FieldEquations`](../lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean)
from `LatticeFacts`, `Chosen`, `VacuumEnergyZero` and
`ShortDistanceFrame freeM`. The frame supplies the other dimension
comparison. Neither a mixture nor a sector free limit occurs as a
hypothesis of this theorem. This is the dimension inequality called
`FieldEquations` in the DAG. No pointwise nonlinear operator identity
is asserted.

[`trim`, `jet_interval` and `massless_interval`](MfiEnd.lean)
apply the result to a single programme and both coupling intervals.
They still use the sector limit. Read the [data](LfiData.lean) and
[interval statements](LfiTargets.lean) for the precise quantifiers.
The strict theorem concludes `StrictInterval`, `FinalMassless`,
`FinalAE`, `Existence` and `Final` under its assumptions.

## Which assumptions remain

| Top-level fields at the pinned definitions | [Native](../lattice_gap_open_20261230/LatticeOpen/Leaves.lean) | [Sector proof](../overlap_sector_rank_20261231/SfrData.lean) | [Here](LfiData.lean) |
| --- | ---: | ---: | ---: |
| Common programme data | 24 | 23 | 22 |
| Family and strictly massless programme | 8 + 25 | 8 + 24 | 8 + 23 |
| Family and regulated programme | 8 + 26 | 8 + 25 | 8 + 24 |

The first reduction removes the separate mixture input `freeLimitLevel`.
The independent proof in [#2093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2093)
addresses the same input. It counts once. The second reduction removes
`fieldEquations`, including the option to supply a free-field test.
[`data`](MfiEnd.lean) proves equivalence with the preceding sector lists.

These counts refer to the displayed theorems at the pinned revision.
The lattice family, disk, formula, existence and normalization of the
programme data, names and the conditions inside their types are also
required. The dynamical, short-distance and other physical estimates
remain open here. This proof gives no unconditional construction,
unconditional mass gap, completion percentage or milestone change.

## Reproduction

See the [proof guide](PROOF.md) for the proof order, checks and attribution.
Use Lean 4.19.0 and the library versions of the
[GoT verifier](../gap_of_theory_20261227/verify.py). From this directory run

~~~sh
python3 -I -B -W error jets.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301
python3 -I -B -W error jets.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301
~~~

For a separate toolchain pass `--lean FILE` and repeated `--library DIR`.
For an existing set of proof objects use `--replay-only DIR`. That mode
rebuilds the statement support separately and replays the project into
an empty kernel environment. It checks supplied sources against the
pins and does not claim a fresh build of the proof objects.

Use a checkout with the stated commit available locally. The flag reads
the predecessors' specified lattice inputs from the Git database. Their
hashes remain mandatory. The local proofs and the parent verifiers still
come from the working tree. The pin matters after
[#2118](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2118).
The interval statements in this package still take `Energy.FamilyEstimates`
with `OnePoint` and the original interval condition. They make no use
of the later `ScalarShift` replacement.

[`jets.py`](jets.py) extends the [sector verifier](../overlap_sector_rank_20261231/interval.py)
with [43 modules](SHA256SUMS), [259 declarations](declarations.tsv) and
eight exact theorem types. It retains all earlier checks. The new
statement modules are [LfiClaim](LfiClaim.lean), [LfiData](LfiData.lean)
and [LfiTargets](LfiTargets.lean).
