# Constructing the currents from the measured fields

[Statement](README.md) · [Quotient step](QUOTIENT.md) · [Trace convention](MEASUREMENT.md) · [Reproduction](REPLAY.md)

## What fixes the current labels

Start with the same parity samples that realize the multiplet on compact real tests. Write $S$ for the Cartesian components of the uncorrected mixed tensor and $g$ for the Minkowski metric. The [field vectors](LocalBounds/CurrentSlots.lean#L17) sampled in the even sector are
$$
 S_{ij}-g_{ij}(S_{00}-S_{11}-S_{22}-S_{33}),\qquad
 \mathrm{sg}_j\,(\mathrm{cart}\,J)_j .
$$
Thus the time charge uses the recovered stress. The Euclidean list of axial components includes the sign that relates it to the original current. Both choices use the same nonzero normalization $\kappa$ throughout the argument.

[The adjoint calculation](LocalBounds/AdjointDescent.lean) tracks the sign of the mixed current under conjugation. The imaginary coefficient cancels it in [Cartesian components](LocalBounds/AdjointCartesian.lean#L35). Subtracting the real metric trace preserves the adjoint pairing on the common domain. This pairing does not imply essential self-adjointness.

An operator and its adjoint can have different literal sample labels even when their actions agree. [fixedDual](LocalBounds/RealDual.lean#L61) fixes a label when its actual point form is symmetric and otherwise uses the old involution. The test criterion uses regularity on the common domain. It yields a parity-preserving involution with the required conjugation property. [RegularCanonical](LocalBounds/RegularCanonical.lean#L51) proves preservation of the readout, locality and cyclicity. [RealRequests](LocalBounds/RealRequests.lean) transfers the same finite requests, variations, rotations and positive-cut values.

The resulting [sampled currents](LocalBounds/CurrentLabels.lean#L38) satisfy both measurement identities previously supplied in the [quotient theorem](LocalBounds/ObservableGap.lean#L27). No change of the sector, supercharges, energy projections or primitive is involved.

## Which normalization is still required

[The remaining Ward identity](LocalBounds/CurrentWard.lean#L38) concerns matrix elements between two finite vacuum words. Use one fixed normalized time kernel and the spatial cutoff at $\max(1,R)$. For each generator and each component, the corresponding bracket with the sampled charge must tend to the bracket with the translation generator as $R$ tends to infinity. The limit is weak on these words. [The comparison](LocalBounds/CurrentWard.lean#L52) identifies it with the weak normalization for the constructed currents. Conservation alone does not identify the value of this limit.

## Choosing a statement

* [The finite theorem](LocalBounds/CurrentGap.lean#L24) allows additional generators. It uses regularity on the common domain and compact variation and rotation identities. Its result includes a finite set of frames with verified relations. Expansion data for those frames are still required to deduce the gap.
* [The direct theorem](LocalBounds/SampledGap.lean#L23) uses the canonical regular extension and assumes all generators are covered by samples. It derives the two compact identities and assumes common expansion data on all orthogonal frames.

Both statements retain the physical dotted charge law, the spin action on the multiplet and its compact covariance, the nonzero scalar root and the actual microscopic expansion. Neither statement supplies that expansion from the regulator.
