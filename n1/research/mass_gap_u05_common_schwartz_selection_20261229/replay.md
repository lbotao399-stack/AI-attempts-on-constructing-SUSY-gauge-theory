# Replaying C1

This proof uses the [proposed statement at e5e3f633](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean)
from [PR #1713](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1713). Its unaudited or changing tip is never
substituted for the pin. The script reads that commit via Git. If a
shallow checkout lacks it, the following fetch requests the exact tree.

```sh
git fetch --no-tags origin e5e3f633ede10d141c2f843d5be4eefb232c0679
```

Use Lean 4.19.0 and the packages pinned in
[the XuGap Lake manifest](../mass_gap_formal_20261227/lake-manifest.json).
This includes Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Build the required Mathlib objects or use its matching cache. From the
repository root, with that Lean on `PATH`, run

```sh
cd n1/research/mass_gap_u05_common_schwartz_selection_20261229
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error verify.py --git --jobs 2
```

`--project PATH` can name another checkout of the same pinned Lake
project. `LEAN_REPLAY_TIMEOUT` sets the timeout per process in seconds.
Its default is 14400. The replay uses no generated XuGap objects from
that project.

## Precisely which declarations are checked

[slices.py](slices.py) reads these pinned files, with full source blob
IDs and byte digests of the resulting inputs in [inputs.json](inputs.json).

| Pinned file | Material used |
|---|---|
| [Fields](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean) | All declarations. Replace the aggregate Mathlib import by the constituent imports used here |
| [GoT definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/gap_of_theory_20261227/GoT/Defs.lean) | `E4` and `Test`, lines 31 and 37 |
| [Limit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean) | Trajectory, renormalization, site positions, derivative profiles, smearing, centering, correlations and `TimeOrdered`, lines 3–100 and 122–125 |
| [Final](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Final.lean) | Scope and `Trajectory.sub`, lines 10–15 and 131–146 |
| [Nodes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean) | `Renormalization.sub`, `Schwinger`, `LimitIs`, `Selection`, `Bounds` and `Compactness`, lines 26–51 and 102–114 |
| [Checks/Dim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Dim.lean) | All declarations including the finite dimensionality proof, importing the fields and finite-list lemmas |

The extractor supplies enclosing namespaces, imports and scope
commands, and appends dependency reports. It copies the selected
definitions and proofs verbatim. The development does not compile
the continuum theory, all the downstream nodes or `GoT.gapOfTheory`.
The target checked here is precisely the draft C1 implication.
In an integration build with the full draft, the three
`XuGap.Common…Input` modules are import shims for `LatticeGap.Fields`,
`LatticeGap.Nodes` and `LatticeGap.Checks.Dim` respectively. Use the
original modules or the slices in any one import graph, since both
define the same declarations.

## Audit surface

The [verifier](verify.py) reads the original 19 U01 sources and
one U05 source and constructs the three statement inputs. It checks
the closed dependency graph, digests, pinned Git blobs with `--git`,
and declaration lists.

| Modules | Expected dependency reports |
|---|---:|
| 19 U01 and 1 U05 | 229 |
| 3 extracted statement inputs | 73 |
| 21 new modules, 85 theorems | 129 |
| 4 fresh joint import clients | 129 repeated |

The full run invokes `lean -j1 --trust=0` in dependency order in a
new temporary package. It checks each specified report by name and
allows only `propext`, `Classical.choice` and `Quot.sound`. Missing
reports, unexpected output or warnings fail the run. A source-only
pass checks the inventory and cannot certify a theorem.

[Proof guide](proof.md) · [Scope](README.md)
