# The mass gap from estimates on the average, in Lean 4.32

Tasks #1639 and #1686. **At present the package contains the text of the statement only; `GapFromAverage` is not proved yet.**

```lean
structure GapAverage.GapAverageInputs extends TargetReconstruction.AverageInputs
def GapAverage.GapFromAverage : Prop := Nonempty GapAverageInputs → GapFromTarget.SuperYangMillsWithGap
```

`GapFluxInputs` of [`gap_from_target_432_20261230`](../gap_from_target_432_20261230) states all clauses that serve only the gap in almost every vacuum sector. The estimates of the notes are about the
average, the limit of the lattice correlations. Here three of these clauses are about the average, and a new one makes the passage to the sectors possible:

| field | content | about | state |
|---|---|---|---|
| `half` | the multiplet of the supercurrent with its coefficients, one chirality | average | open (`HalfMultiplet` of #1686) |
| `trace_ne` | the trace of the stress tensor is not a null label | average | open (`RunningWitness`) |
| `expansion` | expansion at short distance for two fields of dimension at most 5 | average | open (`ExpansionBound`) |
| `rank` | two-point functions at short distance see all labels that are not null, so labels do not become null in the sectors | average | open (`SectorFreeLimit`) |
| `curl`, `rotation_trivial`, `ring`, `condensate` | as in `GapFluxInputs` | sectors | open |

The interaction and the vacuum energy are those of [`AverageInputs`](../target_reconstruction_20261230), also about the average. None of the inputs is proved, and no inhabitant of the structure is constructed.

The idea to test the rank by two-point functions that settle is that of the packages `overlap_sector_*` (#2176, #2220).

Checked for this text: `GapAverage/Statements.lean` compiles in Lean 4.32 against the modules of #2243 and #2242. There is no theorem in it.
