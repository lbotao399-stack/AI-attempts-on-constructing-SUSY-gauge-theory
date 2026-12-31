# The mass gap from estimates on the average, in Lean 4.32

Tasks #1639 and #1686.

```lean
theorem GapAverage.gapFromAverage : Nonempty GapAverageInputs → GapFromTarget.SuperYangMillsWithGap
```

**The theorem is conditional. No clause of `GapAverageInputs` is proved, and no inhabitant is constructed.** It says what is enough.

`GapFluxInputs` of [`gap_from_target_432_20261230`](../gap_from_target_432_20261230) states all clauses that serve only the gap in almost every vacuum sector. The estimates of the notes are about the
average, the limit of the lattice correlations. Here three of these clauses are about the average, and a new one makes the passage to the sectors possible:

| field | content | about | state |
|---|---|---|---|
| `half` | the multiplet of the supercurrent with its coefficients, one chirality | average | open (`HalfMultiplet` of #1686) |
| `trace_ne` | the trace of the stress tensor is not a null label | average | open (`RunningWitness`) |
| `expansion` | expansion at short distance for two fields of dimension at most 5 | average | open (`ExpansionBound`) |
| `rank` | two-point functions at short distance see all labels that are not null, so labels do not become null in the sectors | average | open (`SectorFreeLimit`) |
| `curl`, `rotation_trivial`, `ring`, `condensate` | as in `GapFluxInputs` | sectors | open |

The interaction and the vacuum energy are those of [`AverageInputs`](../target_reconstruction_20261230), also about the average.

There is no map from `GapAverageInputs` to `GapFluxInputs`: these inputs give the logarithmic pair of one test, not of all, so the root has its own proof.

## Proof

1. `reconstruction` and `sectors` ([`target_reconstruction_20261230`](../target_reconstruction_20261230)) give the theory `T` of the average and its sectors `F s`.
2. `Rank.lean`: two-point functions that settle converge in almost every sector along a subsequence, and the rank cannot go up in the limit. With `rank`, a label whose field is zero in a sector is null for the average.
   So `T` and almost all its sectors have the same labels with the field zero.
3. `Frames/`: `T` in the frame of the gap theorem (`Exists`), its operator laws (`Laws`), and its sectors with the labels of the average (`Mixture`).
4. `Expansion.lean`, `Port/`: the expansion at short distance passes from the average to almost every sector. `Frames/Expansion.lean`: this does not depend on the frame.
5. `Frames/Half.lean`: the multiplet is a set of equations between labels and passes to each sector. `Charges.lean`: charges of the sectors with their limits beside words in all labels, from `AverageInputs`.
6. `Compose.lean`: these give the hypotheses of the gap theorem `GapFromTarget.gap` in almost every sector. `Root.lean` is the final theorem, `Nodes.lean` has the statements of the steps.

## Sources

`Port/` is a port from Lean 4.19 of proofs that are on main (`origin.txt` names each file): the leaves `LimitFormBounded`, `ProductsConverge`, `FieldAtPoint`, `Localization` were proved upstream (Claude, through the account of Li Botao).
Their statements are unchanged. `Port/SectorStatements.lean` asks for less than the statement `SectorExpansion` on main: charges, stress tensor, one vacuum and uniform energy bounds are left out, because the proof does not use them.
The idea to test the rank by two-point functions that settle is that of the packages `overlap_sector_*` (#2176, #2220).

## Check

`verify.py` compiles this package (with `--objects`, only this package against finished objects of the others) and checks types and axioms. The pull request says which run was made.
