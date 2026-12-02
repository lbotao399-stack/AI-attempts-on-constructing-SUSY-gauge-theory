# Independent Astra Lean replay

2026-12-02 UTC. Exact NativeFarComplement.lean from the exact supplemental source; SHA256 from cloud stdin ddb2a888b9da59f590ce0790880c8cc85a45e80fc1e1e8dfe0e60d15d611bb99, matches requested pin. Actual installed Lean4.36 with Mathlib, command lake env lean -DwarningAsError=true --stdin. Exit code 0. All 17 declarations compiled; no warnings, sorryAx or additional axioms. Output:

```
'NativeFarComplement.path_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.finite_tilt_tv' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.finite_holder_event' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.tilt_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.tilt_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.mixed_response' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.oscillation_tv' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.path_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.cluster_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.holder_event_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.coupling_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.weighted_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.shell_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.shell_bound_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.heat_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.heat_reversible' depends on axioms: [propext, Classical.choice, Quot.sound]
'NativeFarComplement.heat_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]

```

Scope review of code only: sharp normalized bounded-tilt total variation is proved for finite weighted probability (finite_tilt_tv); finite-event Holder via two finite Cauchy–Schwarz applications; mixed response from already given direct/covariance bounds, conditional path/cluster counting, one-step coupling scalar arithmetic, weighted triangle, rate exponent from given q; shell identity and failure of an overly small shell price, and finite heat noninjective/reversible/idempotent counterexample. None proves actual continuous Haar posterior, mixed-response covariance hypotheses, conditional chart existence, actual graph/master coupling recursion, operator locality, or C15 itself. Those require separate analytic/source proof. No GitHub changes.
