# Testing at fixed level

## The average

For each fixed scale, expand the reflected form in the basis.
[Slot linearity](MlvForm.lean) and [finite summation](MlvSum.lean)
reduce the whole limit to its entries. The first argument contributes
the conjugate coefficients. The same components witness the
[original level condition](MlvLevel.lean). For local comparisons,
choose the bounded finite family in the reference before taking
any limit. Only its diagonal two-point probes enter here.

## The filtration

Write `Pₖ` for the composite of a linear retraction onto level `k`
and the inclusion. Use `P₀` and the differences `Pₖ − Pₖ₋₁`.
Each difference kills every lower level and their sum through
level `k` fixes that level. The proof uses [these two
identities](MlySplit.lean). The retractions need no common
splitting.

For derivative index `γ` and output level `k` put
`d = k/2 + |γ| − 4`. The corresponding [entry](MlyClaim.lean)
of each column, multiplied by `r^(-d)`, must grow more slowly
than every inverse power of `r`. In the forward direction, apply
the difference to the given filtration expansion and use the
vanishing on lower levels. In the reverse direction, reconstruct
the components by [linear extension](MlyExtend.lean) and telescoping.
[Subpower bounds](MpwEnd.lean) are equivalent to decay after
multiplication by every positive power. It suffices to test
`1/(t+1)` for natural `t` by [comparison of powers](MctPower.lean).

Finally, [evaluate the extended maps](MtbRead.lean) on the basis.
This recovers the input columns exactly, with the reflection and
slot order of the original two- and four-point functions.
