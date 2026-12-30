# Local Wilson cofactor estimates and a volume obstruction to a global singular-pair floor

For #145, #153 and C14/C18. Wilson–Majorana, operator Li Botao, derivation by the ChatGPT saturation lane and distinct internal AI review. Input `2bc49aaff6fcbe8e9540c05a3938772989327073`. Companion to the active #278/#280 packets; no change of ownership, regulator, source dictionary or milestones.

- [Saturation](proof.md): exact top-kernel then complement test for source saturation. Degree alone does not guarantee a nonzero coefficient. A sharp Takagi-product bound retains the original signs and all source degrees, including singular strata.
- [Local Green-metric bound](local_low_modes_and_gram.md): a deterministic low singular-mode overlap estimate and a uniform weighted cofactor estimate through exact kernels. The local row price need not carry the inverse of the global floor.
- [Actual-law obstruction](global_floor_obstruction.md): imposing a fixed floor on every singular pair nevertheless costs exponentially in volume at fixed coupling, even at zero bare mass with nonnegative Pfaffian. The proof uses disjoint compact cap events with uniform conditional probabilities against the original vacuum law at zero mass. Small negative masses use the absolute law only for a one-sided bound against the original signed divisor. No claim along the physical logarithmic trajectory.

## Review and replay

Three separate internal analytic passes checked the singular-value/cofactor estimate, `gamma5` reality and orientation, paired Green weighting and complement covariance, and original-law cap/trial estimates including min–max and conditional iteration. The cap argument does not require independence. Ran `node replay.js` and `node replay_second_round.js` for exact finite exterior, mass-shift, packing and coefficient checks. No interacting Haar simulation or Lean proof.

This rules out a volume-free **global** positive-floor shortcut at fixed coupling. It does not supply a localized marked estimate on the running same-history flow or a new point.

## Same-history next-step continuation

[The carried Green metric](carried_green_metric.md) gives one exact Schur/positive-conditional-body source recurrence. Explicit generated quadratic and mixed corrections enter the next radius budget. It controls neither the signed terminal scalar nor higher gauge cumulants, and the charge-contact negative control rules out paying for contacts from unused row radius alone.

## Complete sources in several separated regions

The [multiple-region bound](multiregion_cofactor_bound.md) proves one crossing power for every pair of odd source regions in the complete original bordered coefficient. Four odd regions give a second power; six give a third power. All eliminated-source leakage and regular contact entries enter the same crossing matrix, including at a zero of the original physical Pfaffian. Combining source-free components into one retained block improves the geometric count to `min(96 |S|, 192 |S_mark|)`, where `S_mark` contains the complete active components attached to sources. All other active sites and their interactions remain present.

The original-reference expectation inequality keeps its actual component-linking probability and physical signed-normalization cost explicit. [Independent internal AI review](multiregion_independent_scope_review.md) accepts the stated fixed-negative-mass supplier. The root independently replayed **18,123 exact checks**, including **8,088 complete matching terms** and five immutable source-hash checks. Run the algebra replay with:

```sh
python3 -I -B n1/research/november_c14_local_cofactor_20261202/verify_multiregion_cofactor.py --json
```

The recorded command with a source cache additionally rechecks the five hashes in [the source manifest](multiregion_source_manifest.json). The component event probabilities, the uniform limit as the tuned mass tends to zero, and the complete Ward numerator sign remain open. No milestone or score change is requested.

## Multiple-region locality on every gauge field

The [all-field extension](multiregion_all_field_locality.md) removes the active-component separation event for a fixed negative mass bounded away from zero. Each pair of odd source regions supplies one exponential separation factor in the complete regular-reference source envelope. The constant is explicitly \((20/g)^r\) for \(2r\) original rows, multiplied by their full Gram volume and the original reference damping. Every regular contact, saturated coefficient and original source row remains present.

The integral retains exactly \(Z_{7/32}/Z_N\); two independent histories retain its square. The original two-slice Ward case has one odd pair on each history, so this improvement does not determine its sign or remove its normalization cost.

[Distinct internal AI review](multiregion_all_field_independent_review.md) accepts the stated scope. The final replay passed **456 exact rational-complex checks**, including 24 native source borders, 8 singular saturations, 12 omitted-contact controls, 72 inner Schur comparisons, 180 finite bipartitions and six source hashes:

    python3 -I -B n1/research/november_c14_local_cofactor_20261202/verify_multiregion_all_field.py --json

The [receipt](multiregion_all_field_verification_receipt.json) also records the source-cache audit. Critical-mass uniformity, the physical normalization ratio and the full negative Ward numerator remain open; no score change is requested.
