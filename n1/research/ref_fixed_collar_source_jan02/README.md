# Fixed-collar scalar startup and exact same-top comparison audit (2 January 2027)

This workstream addresses the reference-readiness Steps 08–10/13 regulator mismatch. It is **not a scored gate closure**. The pinned referee branch head was `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`; upstream native source pin `986dd35e0c0c930b90b0cd5886fb066ff7126be0`.

## Verified scope

`SoftCutoffPacket.lean` is a standalone Mathlib proof of the exact compulsory-packet cutoff product, nonzero product support, weighted raw/repaired read equality, and frozen-scalar all-order derivative bound. `SoftCutoffPacket.log` records the successful Lean 4.32.0 `--trust=0 -DwarningAsError=true` axioms replay against Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. It is independent of the not-yet-built native modules; no stronger typed construction claim follows from it.

`SOFT_START.md` gives the scoped mathematical derivation and exact native source mapping. It identifies how the existential physical cutoff can be chosen strictly inside the fixed repair threshold, removing the bare startup raw/repaired ket mismatch even on forced fields. It then identifies the typed scalar-only Branch.start cap/film and exact same-top reselection route. The large native source compilation, actual zero-offset fixed-collar selection and end-to-end theorem remain open. No mass-gap assumption.

## Explicitly unverified candidate integration artifacts

- `candidate/NativeSoftStart.lean`: draft native hard scalar receiver, with sweep covariance completion still required.
- `candidate/RepairUnflagged.lean`: draft native raw-Loom equality.
- `candidate/Hop.same.patch`: minimal candidate patch generalizing same-top comparison, preserving prior hard specialization. It passed `git apply --check` against the pinned assembled native project but was not applied or replayed.
- `candidate/AuditSteps0810.lean`: intended exact native axiom audit after its 6000+ module prerequisites compile. Not yet run.

The candidates are not counted as proofs or in a receipt. Do not alter the score on the basis of this packet. Do not use an already-selected hard-cutoff history as a witness for the fixed-cutoff target.

## Second candidate integration iteration

See `REFERENCE_PORT.md` for the exact fixed-Wilson physical reference,
candidate same-top reselected delivery, generic finite-volume envelope, and
native zero-step gauge frame covariance. Concrete `topLaw` patches preserve
old hard defaults and demand an actual GramM equality; no arbitrary Prop
is substituted for boot. The separate default-parameter example is
Lean-checked, but the native patches and native source files are
uncompiled candidates. No scoring claim.
