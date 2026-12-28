# The scalar relation in the original field space

[Main theorem](LocalBounds/RelationGap.lean#L25) · [Compact formulation](LocalBounds/RelationGap.lean#L64) · [Dotted decomposition](MODES.md) · [Measurement windows](WINDOWS.md) · [Verification](REPLAY.md)

## The remaining local equation

Fix a spatial unit direction $w$. The angular average $\Phi$, the prescription for its finite part and the original multiplet belong to the same [measurement data](LocalBounds/RelationLines.lean#L45). In Lean the scalar remainder is `Φ.part fp () - v^2 • one`. Write it as $b$. The two requirements are

$$
 A(g)b=b\quad(g\in\mathrm{SL}_2(\mathbb C)),\qquad
 \exists\psi\in V,\quad \bar Q_1\psi=b .
$$

Here `M.bar 1` is the second dotted column, with indices starting at zero. Both equalities hold in the original field space. Vacuum factorization alone does not supply $\psi$. The result includes $b=0$. No Hilbert norm or topology on $V$ is needed.

For the same finite tensor orbits and charge transformations, [column_projection_iff](LocalBounds/PrimitiveModes.lean#L80) proves equivalence with the reference projections and their tensor components. [relation_windows_iff](LocalBounds/RelationLines.lean#L80) gives both directions with the other short-distance data held fixed.

## Why the decomposition exists

1. [RightBrackets](LocalBounds/RightBrackets.lean) computes the three Lie brackets on field orbits. For each orbit the coefficient span of its finite polynomial expansion is finite dimensional. [OrbitStrings](LocalBounds/OrbitStrings.lean) differentiates in the quotient by this span. Distinct weights are linearly independent, so raising and lowering a weight vector must terminate.
2. [CartanWords](LocalBounds/CartanWords.lean) uses a polynomial in the Cartan generator to remove each unwanted weight while preserving the affine constraint on the image. [ChiralCommute](LocalBounds/ChiralCommute.lean) and [ColumnSlope](LocalBounds/ColumnSlope.lean) control the other chirality. [pure_column](LocalBounds/PureColumn.lean#L69) obtains a preimage of right weight one annihilated by both left ladder operators.
3. For a highest weight vector $x$ of weight $n$, [OrbitLadder](LocalBounds/OrbitLadder.lean) gives
   $$
   E F^{j+1}x=(j+1)(n-j)F^jx,\qquad F^{n+1}x=0.
   $$
   [DividedSlots](LocalBounds/DividedSlots.lean) uses $F^jx/j!$ as the slots. [SlotPolynomial](LocalBounds/SlotPolynomial.lean) proves the endpoint identities. [Integration along the two unipotent curves](LocalBounds/IntegrateCurve.lean) recovers the field transformation, and [UnipotentPair](LocalBounds/UnipotentPair.lean) covers the group.
4. [LadderColumns](LocalBounds/LadderColumns.lean) identifies the linear term and slot $k+1$ of every degree $2k+3$. [decompose_column](LocalBounds/PrimitiveModes.lean#L32) removes one highest weight string at a time. The resulting finite sum gives the [earlier Casimir construction](MODES.md).

The argument leaves the original finite part, the unit-band and integer-band measurements, the angular dynamics, and the shell Ward and Wilson conditions in place. It does not supply a physical realization of the local equation.
