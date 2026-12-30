# Exact numerical native replay
Source SHA256 e15fa1d216a7aece5f3f04a965f8737c7837988d7e2c6b0c97b44fb8fcd1821b, ActualGeometricMassNodes432.lean. Lean4.32.0 --trust=0 -DwarningAsError=true -j1 replay EXIT0. Four standard axiom reports:
'ActualGeometricMassNodes432.half_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ActualGeometricMassNodes432.geom_coeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ActualGeometricMassNodes432.geom_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ActualGeometricMassNodes432.geom_total_budget' depends on axioms: [propext, Classical.choice, Quot.sound]

Native geometric coefficient budget for q=1/2: each finite denominator product ≥1/4 and endpoint separated absolute coefficient total ≤32 for all d. The closed-form separated coefficient is defined in this module; its identification with actual Lagrange interpolation is the independent mathematical derivation in U08-actual-geometric-positive-mass-node-interpolation-uniform-coefficient-budget-dec30.md, B7 ACCEPT. This file does not prove actual #2154 native Lagrange binding or original positive-mass tiny-node estimates.
