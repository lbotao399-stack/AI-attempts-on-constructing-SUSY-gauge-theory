# A conditional spectral gap from point fields and collision data

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Local bounds](../LocalBounds/README.md) · [Reproduction and scope of the checks](REPLAY.md)

Shaoyang Guo operated GPT-6.3 Astra for this AI-assisted development and verification. The mathematical reference is Kai Xu, [arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2), especially §§3, 6–7 and Appendices C–E. The theorem below is conditional. The construction of a continuum theory realizing its hypotheses remains open here.

## What the theorem says

Read [`XuGap.Compose.gap_from_tensors`](LocalBounds/TensorGap.lean#L32) together with its return type [`from_tensors`](LocalBounds/TensorRequests.lean#L33). Given the common field and symmetry data, the proof selects **two finite sets of probes**. If the corresponding data and bounds are supplied, there is a single $d>0$ such that

* all the reconstructed tensor components at cut $2d$ vanish,
* $HP(d)=0$ and the range of $P(d)$ is the span of the vacuum, and
* every point $(p_0,\mathbf p)$ of the joint support of the physical spectral measure satisfies
  $p=0$ or $p_0^2-\|\mathbf p\|^2\ge d^2$.

The last condition is on the support of the joint measure of the given translations. The conclusion supplies an existential scale. It gives no numerical value for the gap.

The order of choices matters. After the two finite families are selected, a single family of labels, root, expansion data and readout maps must meet the requests on both families. Each test may use its own witnesses for the stated point identifications and estimates. A finite number of probes still asks for bounds over continua of energies and radii. The [strict request](LocalBounds/TensorExpansion.lean#L44) uses the same collision data for the even primitive and the high-spin tensor.

## What still has to be supplied

1. **A common theory.** The sector, strongly continuous translations, generators, point family, charges, locality, cyclicity, point variations, physical currents, stress law and divergence must hold on the same spaces. The compact primary tests and the real smears at every positive cut have to agree with the displayed readout and packet. The strong continuous spin action must implement the stated transformations of the translations, fields, axial tests and dotted charge.
2. **Collision and point data.** One needs a nonzero $\xi$ and $v^2=\xi$, the point rotations, and the [compact field identifications](LocalBounds/CompactFields.lean#L37). For the first family see [`expansionAt`](LocalBounds/CollisionLabels.lean). For the strict family the [weighted expansion and tensor requirements](LocalBounds/TensorExpansion.lean#L44) include the evaluation bound, the point primitive, all positive cuts of the inward $M(t)$ for $t\ge0$, and the low-energy identities on the specified point and orbit terms. The [four weights](LocalBounds/SiteWeights.lean#L47) are $0,3/2,1/2,2$ in label order. The parity conditions are explicit in the request. Identifying the actual high components with the prescribed point tensors is also an input. A Casimir value by itself does not give such an identification.
3. **Transfer estimates.** Both families still require [`transferBounds`](LocalBounds/PhysicalSites.lean#L50) for the actual six separated terms and the two collision outputs. In particular a common $A$ must bound the two tested operator norms for all sufficiently small positive $e$ and all $0<\rho\le1$ by
   $A e^3\sqrt{\rho}$ and $A e^{5/2}\rho^{3/2}$, respectively. Control of the two vacuum columns alone would leave the operator estimates open.

In particular this directory supplies neither a nonvanishing argument for the physical condensate nor the microscopic matching of the Wilson data. There is no change to the project score.

## How the new modules fit together

The [earlier entry from translations](../LocalBounds/A2Gap.lean) starts from displacement hypotheses. The following steps construct progressively more of its input.

* [Time-line restriction](LocalBounds/LineLift.lean), [the two-site fields](LocalBounds/TimeSites.lean) and [the common seed](LocalBounds/CommonSeed.lean) relate compact point tests to actual separated words. [The displacement argument](LocalBounds/SharedDisplacement.lean) keeps the ordinary readout and both vacuum columns on the same regularization. Making separate primitive choices for different tests would not justify this step.
* [Ordered products](LocalBounds/WordBounds.lean) put the low-energy cuts only on the outside of a word. The [strong limit](LocalBounds/WordStrong.lean) treats the adjoint and original columns together. [The tilted time-line comparison](LocalBounds/BoostSites.lean) reduces the transformation of an ordered product to single-field weights.
* [Inward motion](LocalBounds/ActualSegment.lean) gives the identity on a finite logarithmic segment. [The collision identity](LocalBounds/CollisionStart.lean) uses the common finite part and the angular term. [Closed-subspace integration](LocalBounds/LocalIntegration.lean) and [the primitive construction](LocalBounds/PrimitiveLocal.lean) prove localization of the even output. The energy order is common while the constants may depend on the finite segment.
* [Polarization](LocalBounds/Polarization.lean), [the symmetric tensor span](LocalBounds/TensorSpan.lean) and [the dotted decomposition](LocalBounds/DottedRead.lean) give the finite high-spin readout. [The two-column argument](LocalBounds/C5Read.lean) obtains the strict timelike estimates from the field data. The [last reduction](LocalBounds/TensorRequests.lean) then passes the very same witnesses to the preceding implication.

The files under [LocalBounds](LocalBounds/) here extend the sibling [LocalBounds](../LocalBounds/) source root. Both use the module prefix `LocalBounds`. The [verifier](verify_fields.py) rejects duplicate modules, duplicate public theorem names, missing imports and unpinned source files.
