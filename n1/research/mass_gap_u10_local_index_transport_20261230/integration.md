# Independent import check

This optional client tests that the second variant of the
[replay](replay.md) loads alongside the original lattice
statement, its sector projection and a proof of the
chessboard estimate. It uses the original graph of
[#1990](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4769e4c09ac6fceab33b8a0d9fd6b05094f315ed/n1/research/mass_gap_u05_anisotropic_chessboard_20261230/replay.md),
without its `--freeze` option. My two retained directories
were `/workspace/scratch/ch-full` and `/workspace/scratch/tc-graph`.

## Assembly

1. Take the project modules from the chessboard build.
   The SHA-256 of its `manifest.json` is
   `0877d69a6a28fc26a747772a9d94b1ea028670809bd5c340482093a8529cd1ae`.
2. Starting from [`LatticeGap.Checks`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d166fd5f374cb55a3659b9b37fc45402be808fea/n1/research/lattice_gap_statement_20261229/LatticeGap/Checks.lean)
   and `LatticeGap.Nodes` use their `LatticeGap.*`
   imports at `d166fd5f374cb55a3659b9b37fc45402be808fea`.
   I checked the 17 sources in this list against the
   Git blobs. Nine were new, the eight modules under
   `LatticeGap/Checks/` followed by `LatticeGap/Checks.lean`.
   Compile each new file in import order, in this one
   project root, by `lean -j1 --trust=0 -o File.olean File.lean`.
   Use the same pinned libraries and only this project
   root on their search path.
3. Compile the [sector client](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34221ab9943131464e083c659bd4aaa43c283bf2/n1/research/mass_gap_u19_cross_family_decision_20261230/Projection.lean)
   as `Projection.lean` there, adding `-DwarningAsError=true`.
4. Add the sources and objects in the local index graph
   [manifest](replay.md). Use the original `LatticeGap.Fields`
   version. The only module outside `XuGap` in that manifest
   is `LatticeGap.Fields`. I required byte equality of both
   files for **every** shared module before combining the
   environments. All 21 common sources and all 21 common
   objects agreed.
5. Save the following as `IntegrationCheck.lean` with a
   final newline. Its SHA-256 is
   `9853556ab3b8f90cb6742ec0dea3e792ef13c9e0af22ea7e8689102905edf927`.
   I ran `lean -j1 --trust=0 -DwarningAsError=true IntegrationCheck.lean`
   with `LEAN_NUM_THREADS=1` in this combined root and
   verified all 28 named reports. Every one had just
   `propext`, `Classical.choice` and `Quot.sound`.

```lean
import XuGap.TransportAll
import Projection
import LatticeGap.Nodes
import StripBound.Operator
open LatticeGap LatticeDag.FieldNodes GoT
example : Existence → Final := final_of_existence
example : GapOfTheory := gapOfTheory
example (P : Programme) (E : Euclid P) : Chessboard P E := StripBound.chessboard P E
#print axioms LatticeGap.Final
#print axioms LatticeGap.Existence
#print axioms LatticeGap.Final.vacuum
#print axioms LatticeGap.final_of_existence
#print axioms LatticeGap.FinalMassless.final
#print axioms LatticeGap.FinalAE.final
#print axioms LatticeGap.expect_rows
#print axioms LatticeGap.expect_one
#print axioms LatticeGap.Trajectory.sites_unbounded
#print axioms LatticeGap.null_strict
#print axioms LatticeGap.mean_corr_unique
#print axioms LatticeGap.excited_of_good
#print axioms LatticeGap.not_limit_zero
#print axioms LatticeGap.not_ren_zero
#print axioms LatticeGap.sym_of_clauses
#print axioms U19Review.spectral_support
#print axioms U19Review.projector
#print axioms U19Review.exact_sector
#print axioms U19Review.selected
#print axioms GoT.gapOfTheory
#print axioms StripBound.chessboard

example : XuGap.LocalIndex.FullClaim := XuGap.LocalIndex.full
#print axioms XuGap.LocalIndex.full
#print axioms XuGap.LocalIndex.verified
#print axioms XuGap.LocalIndex.from_probe
#print axioms XuGap.LocalIndex.uniform_pressure
#print axioms XuGap.LocalIndex.all_sectors
#print axioms XuGap.LocalIndex.real_parts
#print axioms XuGap.LocalIndex.actual_window
```

The statements coexist in one environment. This does
not turn an implication into a proof of its premises.
In particular the first example still takes
`Existence` as input. The kernel and roster checks in
[Replay](replay.md) are separate.
