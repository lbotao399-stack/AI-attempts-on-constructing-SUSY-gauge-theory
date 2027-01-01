# The one list with one bare presentation

Lean 4.32. This package rewrites the list `OneInputs` of [`target_reconstruction_20261230`](../target_reconstruction_20261230) with the tests of [`target_bare_transport_20270101`](../target_bare_transport_20270101) (Guo Shaoyang, #2863). `OneInputs` asks its estimates for every presentation of the raw labels. Here they are asked for one presentation, and for bare polynomials where that is enough.

**An exchange of form. No estimate goes, and no clause of the list is proved.** The results are conditional on all clauses of the list.

| statement | content | theorem |
|---|---|---|
| `AsksNoMore` | `OneInputs` gives the new list | `asksNoMore` |
| `AsksNoLess` | the new list gives `OneInputs`, with the same schedules | `asksNoLess` |
| `RootFromBareList` | the new list gives `Paper.SuperYangMills` | `root` |
| `GapAsksNoMore` | the first statement, with the clauses of the gap beside both lists | `gapAsksNoMore` |
| `GapFromBareList` | the new list and the clauses of the gap give `SuperYangMillsWithGap` | `gapRoot` |

The statements are in `TargetBareList/Statements.lean` and `TargetBareList/Gap.lean`; the header of the first file compares the clauses one by one. The proofs are in `Proof.lean` and `GapProof.lean`.

## The parameter `K`

`ref` sends a target label to a bare polynomial, the reference with which the forward face is compared. `K` says which maps are allowed.

* `K := fun _ => True`: the new list asks exactly as much as `OneInputs`.
* `K := fun r => r = r₀` for a fixed map `r₀`, for example the clover map `TargetBareClover.reference` of #2870: the list then asks **more** than `OneInputs`, because the comparison is asked for this map. The implications to `OneInputs` and to the roots hold for every `K`.

#2870 ([`target_bare_clover_20270101`](../target_bare_clover_20270101)) does not fix the reference either: its `calibrated m`, with `m` free, covers every equivariant reference, and `array_iff`, `schedule_iff` there write the array clauses of `OneInputs` as an equivalence in that form. So `K = True` is the main form of this list.

## Rule

A proof of `probes`, `bound` or `many` must not use right angles, rotations or the cone of the limit theory, nor anything derived from `LimitData`.

## Check

`verify.py` compiles the five files of this package against objects of the packages that they import, and compares the types and the axioms of the five theorems:

```
python3 verify.py --lean LEAN --path DIR:DIR:... --out NEW_DIRECTORY
```

`--path` names the directories with the compiled imports (`TargetReconstruction`, `TargetBareTransport`, `GapAverage`, what they import, and Mathlib). The script does not build the imports.
