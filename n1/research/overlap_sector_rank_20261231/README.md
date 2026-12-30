# Sector rank and the massless coupling interval

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), D07.2, D08, D09, D12, U10 and U17. Guo Shaoyang is the human operator. OpenAI GPT-6.3 Astra (Codex) wrote and tested this contribution.

The [sector argument](SfrNull.lean) recovers `Programme.NullFields`
from the Gram limit in the sectors. In particular the **separate
assumption `FreeLimitLevel` on the mixture can be removed** from the
two terminal lists of [open assumptions](../lattice_gap_open_20261230/README.md).
We do not infer `FreeLimitLevel` itself. The [short-distance frame](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/Frame.lean)
and `SectorFreeLimit` remain hypotheses. Proving them physically might
still use estimates on the mixture.

## Conclusions

[`zero_sector_interval`](SfrEnd.lean#L47) proves
[`ZeroSectorClaim`](SfrTargets.lean#L54). For almost every coupling
in the retained interval, the massless trajectory of the original
family admits a further thinning satisfying `OnGrid`. It also proves
the native `FinalMassless`, `FinalAE`, `Existence` and `Final`. The
massless trajectory is fixed before choosing any of the thinnings.
The hypotheses include a massless programme on a further subgrid,
including its zero-mass contact estimate.

[`sector_interval`](SfrEnd.lean#L26) proves
[`SectorIntervalClaim`](SfrTargets.lean#L42) with the original
comparison and contact estimates for a residual regulator. It retains
the cut geometry and bare coupling, allows the residual mass to be
extended off the selected grid and gives `FinalAE`, `Existence` and
`Final`. This route does not assert `FinalMassless`.

The two almost-everywhere qualifications concern couplings and vacua
within each resulting theory. Neither the subsequences nor the gaps
are asserted uniform. Both conclusions are conditional.

## Which inputs change

| Named fields | [Native](../lattice_gap_open_20261230/LatticeOpen/Leaves.lean) | [Here](SfrTargets.lean) |
| --- | ---: | ---: |
| Coupling family | 8 | 8 |
| Common programme fields | 24 | 23 |
| Massless programme including the common fields | 25 | 24 |
| Regulated programme including the common fields | 26 | 25 |
| Family plus massless programme | 33 | 32 |
| Family plus regulated programme | 34 | 33 |

These counts describe the pinned structures in this comparison.
The independent proof in [#2093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2093)
removes the same input. The reduction counts once across the two proofs.
The propositions inside the data types, including the lattice family,
disk and formulas, selection of a programme under the stated conditions,
normalization, names and the massless identities, are also required.
The counts say nothing about the relative difficulty of the estimates
or the percentage of the construction formalized.

[`input_comparison`](SfrCompare.lean) maps both original lists to the
new ones. In the [common list](SfrData.lean) the field-equation input
can also be supplied by an independent algebraic test on the free model.
[`field_equations_test`](SfrEquations.lean) proves the equivalence in
the presence of the stated frame, energy, dynamics, sector and
reconstruction assumptions. The test still has to be proved in every
weight. No physical estimate, unconditional construction, unconditional
mass gap or change in the official milestones is claimed here.

See the [proof guide](PROOF.md) for the order of construction,
the quantifiers on the readings, the dependency comparison and the
upstream contributions.

## Reproduction

Use Lean 4.19.0 with the library versions of the
[GoT verifier](../gap_of_theory_20261227/verify.py). From this directory run

~~~sh
python3 -I -B -W error interval.py --sources-only
python3 -I -B -W error interval.py --jobs 8
~~~

[`interval.py`](interval.py) extends the
[sector reconstruction client](../overlap_reconstructed_sectors_20261230/junction.py).
It checks the [source pins](SHA256SUMS), ten [upstream inputs](upstream.tsv),
the [declarations](declarations.tsv) and all earlier checks. The new
package contains 23 Lean modules with 29 theorems, 20 definitions,
three structures and one abbreviation. Thirteen theorem types are
compared with their pinned propositions. The second command rebuilds
the project and the separate statement graph, compares the statement
object bytes and replays the kernel client.

For a separate toolchain pass `--lean FILE` and repeated `--library DIR`.
For matching first-stage objects use `--replay-only DIR`. To recover the
exact lattice inputs after an upstream edit, append
`--upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301`. This selects
only the named upstream blobs for this verifier and its predecessor
from the local Git object database. All source hashes remain mandatory.

### Verification record

We ran both source modes and the generated replay client. The first
build added ten upstream modules and 23 local modules to the verified
4,343-module project from #2096. In a second tree we reused the matching
clean rebuild of those 4,343 modules and compiled all 33 additions
again. All source and object hashes matched across the two trees.
No previous module imports an addition. The 3,193 statement and
support modules came from the second tree.

Lean 4.19.0 (`6caaee842e94`), project compilation with `--trust=0`.
The empty-environment replay accepted 4,376 project modules, 102,505
constants and 4,184 declaration checks. The only axioms were `propext`,
`Classical.choice` and `Quot.sound`. The generated kernel client's SHA256
was `9822861818a3d99bde35ada3574dc25732abe59a2a7d413717cb872d3ffa3d4d`.
