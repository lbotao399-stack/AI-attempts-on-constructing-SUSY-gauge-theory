# Which energy bands need measurements?

[Statement](README.md) · [Reference frame](REFERENCE.md) · [Original smearing and products](LABORATORY.md) · [Replay](REPLAY.md)

[`gap_from_window_tests`](LocalBounds/WindowGap.lean#L26) and [`gap_from_compact_window_tests`](LocalBounds/WindowGap.lean#L63) keep the two choices of field and charge hypotheses in the [reference theorem](REFERENCE.md#choosing-an-entry). They use the same four field labels on each frame and the [original ordered products](LocalBounds/RawProduct.lean#L36). Their difference from the preceding result is the short-distance information required on each energy band.

| Measurement | Where to measure | What must be common |
| --- | --- | --- |
| Scalar angular error $U$ | The unit energy band | One envelope $b(t)$ tending to zero for all vector pairs |
| Two offset columns $N$ | The unit energy band at $(1,0)$ and $(0,1)$ | The underlying angular data and eventual linearity of the tests in the two coordinates |
| Even radial word $M$ | All positive integer energy bands | The same restored Wilson expansion and order across bands for a given ray |

The quantifiers are given in [`windowLines`](LocalBounds/WindowLines.lean#L68). The common angular measurements are fixed for each spatial direction before choosing the normalized orthogonal spinor. The two basis spinors used for $N$ need not themselves be orthogonal to that direction.

## Why these bands suffice

For $U$, fix the logarithmic distance $t$ and test the two expressions on $P_1u,P_1v$. For all sufficiently large $t$, the absolute error must eventually be at most
$$
 b(t)\|u\|\|v\|+\delta
$$
for every $u,v$ and every $\delta>0$. The threshold in the shrinking time window can depend on $t,u,v,\delta$. [The equivalence](LocalBounds/BandRemainder.lean#L50) passes to that limit first. The common $b(t)$ then gives the operator bound. Conversely the norm of the difference provides an envelope. Convergence at large $t$ separately for each pair would be insufficient.

For $N$, each basis column can have its own restoration order, number of terms, coefficients and positive decay rate. [Restriction to the unit band](LocalBounds/UnitWilson.lean#L50) absorbs the restoring factors into two bounded transformations. The [image](LocalBounds/WilsonImage.lean) and [sum](LocalBounds/WilsonPair.lean) of the expansions preserve measurability and local integrability. The slower of the two rates controls the sum. [The two-column construction](LocalBounds/TwoRadial.lean#L44) recovers a common gradient and the restored identities for every $0<e\le1$.

For $M$, [nested cuts](LocalBounds/Subband.lean#L61) extend the integer measurements to all positive real bands. Localization still uses the high-energy measurements. The unit band alone would leave this step uncovered.

## Exact extent of the reduction

[The band comparisons](LocalBounds/CutReadings.lean#L45) use the proven window limits of the same measured products. They give equivalences with the operator statements on the specified bands. [The earlier data imply the window tests](LocalBounds/WindowLines.lean#L87), and [the window tests give the laboratory input](LocalBounds/WindowLines.lean#L104). No converse from the unit band to a common error bound on the full smooth core is claimed.

As in [the comparison with #1153](REFERENCE.md#scope-of-the-comparison), transferring between formulations requires matching the separated products, angular expansion, physical projections and restoration kernels. The actual Wilson expansion, its sector interpretation and the other physical inputs in the [reference theorem](REFERENCE.md) remain open.
