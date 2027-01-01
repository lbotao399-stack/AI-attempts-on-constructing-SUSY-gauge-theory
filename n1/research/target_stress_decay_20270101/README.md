# One stress insertion at large heat times

This packet proves the decay implication in [§2, equations (2)–(4)](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md#2-a-single-field-between-two-long-heat-factors) for construction E15.2 and E16.2. The argument uses the actual [point forms](../target_reconstruction_20261230/donors/Recon/Stmt/Fields.lean) in the positive-energy representation. It has no spectral gap hypothesis and uses no conclusion about the energy-momentum spectrum of a putative final theory.

For a finite nonempty family of point forms write $B(E)$ for the maximum of the norms of their compressions to $[0,E]$ and $D(r)$ for the maximum of their norms between two heat factors at time $r$. All constants can depend on the sector. Given the indicated low transfer, real-time action and initial smallness, [original](TargetStressDecay/Final.lean#L63) proves simultaneously for every natural $M$

$$ B(E)=O(E^{5+M})\quad (E\downarrow0), \qquad D(r)=O(r^{-5-M})\quad (r\longrightarrow\infty). $$

One fixed order $N>\max(24,2m)$ of the large-test tail suffices, where $m\ge5$ controls polynomial growth of the compressions. The proof chooses the order before $M$. The scalar estimates alone can fail at $N=24$. The [example](TargetStressDecay/Critical.lean) makes no physical realization claim.

## What can be checked at finitely many energies

[all_orders](TargetStressDecay/Final.lean#L32) gives a second entrance. Keep the source estimates and fix the constants. A sufficiently small heat reading at one energy $E$ and a finite sequence of upper bounds at $2^j E$ up to unit energy are necessary and sufficient for all the powers above. The exact threshold depends on the **same** upper bound used in the finite sequence. No information at energies below $E$ enters [Calibrated](TargetStressDecay/Calibrate.lean). An operator norm reading here concerns the whole Hilbert space and can still be difficult to obtain.

[short_iff_long](TargetStressDecay/Rates.lean#L36) and [little_iff](TargetStressDecay/Soft.lean) are independent results for every natural order, requiring only the original point forms, heat and cone. They identify both the big-O and the little-o conditions in the two normalizations.

## Boundary of this result

The application to the continued hook and its adjoint needs the compressed estimates on the corrected, common physical family. In particular [Resolution](TargetStressDecay/LowTransfer.lean) includes the small-transfer reading in (1). [LocalAction](TargetStressDecay/Point.lean) requires a genuine two-order commutator, estimates on both separated parts of the large test, and the successive weak limits. The smallness in (1) or a passing finite panel is a further input. This file does not supply the corrected microscopic sources, the local plateau, the selected sectors or the enclosing-product and numerical-contact arguments of §§3–5. It gives no witness of `OneInputs`.

[Proof and exact input map](PROOF.md) · [Joint Lean entry](CheckStressDecay.lean) · [Reproduction and checks](RECEIPT.md). Research for #1639 and #305. No scoring change.
