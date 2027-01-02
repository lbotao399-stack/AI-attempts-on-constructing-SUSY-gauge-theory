# Step18Core independent strict replay

Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997. Command with the corresponding Mathlib build library path:

```
lean -j1 --trust=0 -DwarningAsError=true -o Step18Core.olean Step18Core.lean
```

Exit 0. Three exact roots print only `propext`, `Classical.choice`, `Quot.sound`:

```
'Paper.Step18Core.fixed_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.Step18Core.period_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.Step18Core.eventual_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Source SHA-256 `3c3c4095214669cd24b3e4b86b251895a6c39f66265fa84290295f02167a41bd`.
Log SHA-256 `42c6d6216b5e3ab3f755d80453811b2468aa9f3e7308c17dafe3da6cfc8fa892`.

This receipt is for the generic mathematical finite-matrix and compact-half limit core only. It is not a native import of Paper.Target, a proof of the preceding physical inputs, or T18 score credit.
