# Exact same-radius predictor geometry: strict replay

Lean 4.32.0 (commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release)
replayed `ActualSamePredictorPatchGeometryJan02.lean` to an olean,
exit 0. Source SHA256
aef919ce2a8bd91915589ee75ee58b00f2e369cfb95a2a79419c4f1172cc94fa;
olean SHA256 fb967bac08e0d1c97cc575c62c98fe6e23cd6b99fe1d3f3d595ad081d8bfb346.
All eight printed axiom sets are subsets of the standard three;
no sorryAx. Exact captured replay output is in the accompanying log.

The strict leaf parametrizes the full patch by its actual given radius
r, with all (2r+1)^4 members, unique lift and actual draw membership,
including both admissible choices. It does not equate distinct radii.
The literal original first raw source at main 4bdfc2e
`n1/research/dot_actual_literal_held_C3_and_target_finite_law_20270101/Step05ActualQ0Canonical/Step05Strict/Step05ActualNativeCanonicalRectangle432.lean`
defines rawTopNativeStationaryRadius432=(J+3)L-1.
The original same-law choice is therefore the strict theorem
actualFixedPatchOlderAdmissible and the record
radius=(J+3)L-1, containsDraws supplied by that theorem for L>0.
The previous rounded-up radius belongs to a separate admissible source.
No claim that this verifies the missing actual measured-reference
native adapter or a rubric gate.

Reproduction: compile the prior strict ActualCanonicalFullPredictorPatchJan02
dependency, then use the same Lean 4.32 / mathlib path to run
`lean -o ActualSamePredictorPatchGeometryJan02.olean ActualSamePredictorPatchGeometryJan02.lean`.

Additional compatibility replay: the sequential strict 4.32 command
for Sprint23RegularGas, Sprint23ExclusionEstimates and
Sprint23ConnectedExclusion completed all three (commands chained by
&&, actual olean objects exist); the final physical-footprint leaf
failed on its missing NormedCommRing Complex import. The three
successful source and olean hashes are:
- RegularGas: source 304bab9d1a4366a10b9fbce011879f3fd27aaa2a8a8d0c02714b9324228ebdd7,
  olean 227010c6decce37c41549ace1df12ae13770d62f55c94233cc389d7b13515bd3;
- ExclusionEstimates: source c21f319ca5c5c739ed9658bc366f34e144260d2539c957df8074506102ab30cf,
  olean f1cf574f8696d589dbb0f73d083e0c3e4a4b8fecd13c483b529cd97cb75c9bd8;
- ConnectedExclusion: source 643af8ded5b84fe6524072e5fd263b69555b05ae718a58df432e0da13ae26c36,
  olean 6be5649d124daf2993cdbe4bc0c9243444f4de774f23d92ae1a44db3a100c026.
These are compatibility copies of the original finite gas conclusions,
not proof of the physical generated component emitter. A corrected
footprint import is undergoing separate replay; no passing receipt yet.
