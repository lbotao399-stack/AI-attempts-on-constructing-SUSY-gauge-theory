# B7 exact strict native direct stdin receipts, 2027-01-01 UTC

All five exact final source bodies read from source archive listed below. Executed in attached cloud restored Lean 4.32.0 (commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35) with exact restore-native toolchain and Mathlib compiled imports. No local source/log output file because the shell is read-only; this note transcribes the actual captured tool stdout and exit fields. No claiming physical heavy dependency replay. Command for each, from repository workspace:
```
export LEAN_PATH="$(pwd)/restore-native/mathlib/.lake/build/lib/lean:$(find $(pwd)/restore-native/mathlib/.lake/packages -path '*/.lake/build/lib/lean' -type d | paste -sd :)"
printf %s '<exact source contents plus #print axioms commands listed below>' | restore-native/toolchain/bin/lean --stdin -t 0
```
The printed axiom names are exact. Each observed process reported exit_code 0. No sorryAx in any final receipt.

## B7ActualOldWholeSiteClassOrdinal432.lean
SHA256 5584d053cf5ddab4e337ad71623d49aeb4ecb7bcd43a609f455ffbea2b300c1f. Final import Mathlib.Data.Fintype.EquivFin. Session 16577, chunk ba3a51, exit_code 0. Earlier source e11a6fa8 same theorem body with broad import also exited 0, but final minimal import proof+axioms is the operative exact receipt. Captured stdout:
```
<stdin>:30:8: warning: automatically included section variable(s) unused in theorem `Step17Source.Occupied.Marked.actualOldWholeSiteClassLegClass432`:
  [Fintype Class]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype Class] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'Step17Source.Occupied.Marked.actualOldWholeSiteClassLegEquiv432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldWholeSiteClassLegClass432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldWholeSiteClassLegTransport432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldWholeSiteClassCoordinateResolutionTransport432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldWholeSiteClassCoordinateResolutionClass432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## B7ActualOldPositiveRootHitSubsetPresum432.lean
SHA256 a1b39fed1b54088d7aa0ddaa87293837e45f7e7bd57945002c695000e088417a. Session 21263, chunk fafc49, exit_code 0. Captured stdout:
```
<stdin>:12:0: warning: automatically included section variable(s) unused in theorem `Step17Source.Occupied.Marked.actualOldPositiveSubsetExpSum432`:
  [DecidableEq Label]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq Label] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
<stdin>:41:13: warning: Variable name `ha` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'Step17Source.Occupied.Marked.actualOldPositiveSubsetExpSum432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldPositiveSubsetMissEq432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldPositiveRootHitSubsetsExact432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldPositiveRootHitSubsetsBound432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## B7ActualOldWeightedComplexMayerMajorant432.lean
SHA256 aa37ae988f09835a68b0666b5b13e34f4d79ef09192e1e058edc1b5365a4833f. Session 68674, chunk a2255a, exit_code 0. Captured stdout:
```
'Step17Source.Occupied.Marked.actualOldComplexMayerNormExp432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Step17Source.Occupied.Marked.actualOldMayerWeightConvex432' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step17Source.Occupied.Marked.actualOldWeightedComplexMayerNorm432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## B7ActualOldPhysicalRootChargePresum432.lean
SHA256 e66480ef462d3266727bda4d48c4e17fa9043140bbbb0266cd627e63a2f8e1df. Session 44211, chunk d9618c, exit_code 0. Captured stdout:
```
<stdin>:13:0: warning: automatically included section variable(s) unused in theorem `Step17Source.Occupied.Marked.actualOldPhysicalRootChargePresum432`:
  [DecidableEq Label]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq Label] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'Step17Source.Occupied.Marked.actualOldPhysicalRootChargePresum432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## B7ActualOldFactorRootHitLocalMass432.lean
SHA256 65ac89788884ef1032977638c797270446b53db1cbd4b2a222ea1e59cf809e4b. Session 79679, chunk bbce78, exit_code 0. Captured stdout:
```
'Step17Source.Occupied.Marked.actualOldFactorRootHitLocalMass432' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The #print axioms command for each fully-qualified name is exactly that name following `#print axioms`. All original actual occupied/physical clients importing these generic roots remain source-only unless independently replayed by another verified build.
