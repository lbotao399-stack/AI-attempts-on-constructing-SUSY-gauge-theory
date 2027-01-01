# A centered bare reference and its exact finite-lattice comparison

This packet constructs the 26 independent columns in `Paper.Bare`, proves their spin and reflection laws, and locates exactly where a forward-plaquette comparison still needs an estimate. All statements are in `TargetBareClover`. The end points are [Detection](TargetBareClover/Detection.lean), [OneArray](TargetBareClover/OneArray.lean) and [Physical](TargetBareClover/Physical.lean).

**At any cutoff with at least two sites on each coarse side**, two arbitrary linear combinations, one of forward fields and one of centered fields at the same site, are equal for all link configurations precisely when their scalar coefficients agree and the antisymmetric strength coefficients vanish separately in each combination. For the original Wilson weight at every real coupling, six nonnegative scalar integrals detect this equality exactly. These are second moments of extracted Grassmann coefficients. No positivity of a general fermionic word is used.

**For the existence problem**, `schedule_iff` is an equivalence at each fixed family `P` in the original [OneInputs statement](../target_reconstruction_20261230/TargetReconstruction/Statements/OneInputs.lean). It gives explicit choices of the label map, wave matrix and mixing operator with the required algebraic laws. Every admissible wave matrix and mixing operator is fixed by these constructions. The reference can be chosen from one fixed linear endomorphism of the bare algebra, independent of both indices. It can act on spectators outside the span of the 26 columns. The estimates on the resulting fields are still required.

## What to use

| Need | Lean result |
|---|---|
| Literal target on the doubled torus, including the seam | [`literal` and `exact_difference`](TargetBareClover/Forward.lean) |
| Centered reference independent of period and cutoff | [`equivariant` and `reflected`](TargetBareClover/Reference.lean) |
| Coordinate recovery and the precise kernel | [`on_coordinates` and `exact_kernel`](TargetBareClover/Reader.lean) |
| All right-angle compatible extensions to bare observables | [`criterion`, `away` and `same`](TargetBareClover/Freedom.lean) |
| Strict discrepancy of a single oriented component | [`strict`](TargetBareClover/Strict.lean) |
| All simultaneous linear identities | [`exact_iff` and `six_iff`](TargetBareClover/Detection.lean) |
| Unrestricted trial matrices and a genuine `IsBare` witness | [`raw`](TargetBareClover/Wave.lean) |
| Exactly what the surviving slot comparison measures | [`probe_entry` and `calibrate_all`](TargetBareClover/Frame.lean) |
| Fixed presentation, freedom of the reference and existence | [`physical`, `physical_iff` and `array_iff`](TargetBareClover/OneArray.lean) |
| Common subsequences, energy and schedules | [`schedule_iff`](TargetBareClover/Physical.lean) |

## What is left to prove

Fix the same period sequence, lattice sizes, cutoff function, fitted real bare coupling and selected energy throughout. The six conjuncts of `tests` are distinct from the six scalar integrals above.

1. Prove the original `ProductBounds` on the target fields with the chosen wave matrix.
2. Establish the bare bounds on the same array.
3. Prove all 26 separated mixed-word comparisons with the fixed calibrated reference. Take the cutoff limit at each fixed period, with arbitrary mixed prefix and suffix, the original slot order and the common normalization.
4. Supply the full `WordComparison` at each order.
5. Prove the separated many-source growth bound in `many` on every required subsequential bare limit.
6. For each cutoff limit and subsequent period limit, select convergent energies and supply `LimitData` when their limit is nonpositive.

The original evenness and `P.Estimates` and the joint selections of indices and energies remain in `schedule_iff`. The construction of a bare witness alone supplies none of those estimates. The strict finite-site discrepancy gives no uniform lower bound as the cutoff is removed. In particular it is compatible with a vanishing renormalized difference on separated words. A proof using one fixed physical calibration must still justify that choice.

## Sources and checks

The geometric distinction comes from [packet 211, §§1–4](../native_referee_source_packet211_20261231/actual-forward-face-right-angle-same-Z.md), blob `4e84cbfccc1ba7da00261d15e850468fa84facb1`. We use the original `Paper` definitions and Step 03, the [fixed label reduction](../target_label_motion_20270101/README.md), [bare presentation transport](../target_bare_transport_20270101/README.md) and [spin conventions](../target_label_free_20270101/README.md). The pulse separation and the extension to arbitrary spectator actions are proved here. See the [argument](PROOF.md), [joint import](CheckClover.lean) and [verification and replay instructions](RECEIPT.md). This is a construction result in the indicated scope. It makes no score or gate change.
