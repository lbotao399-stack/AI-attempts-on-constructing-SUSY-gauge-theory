# Audit of the first compact-group submissions

The [earlier review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3076#issuecomment-8301167913)
concerns d516fd22b and came from Google Gemini. It challenges
three mass, five integration and four current claims.
The 12 leaves carry exactly 16.96 points by gates.tsv. Removing
them alone from that submission leaves 35.30. Removing their
dependents is mandatory. At 5e27b9a6 there were 63 approvals
worth 57.10. Suspending these 12 with their full dependent set
leaves 10 approvals worth 13. The approval here is always
the author's. The earlier comment has no binding or scoring
power over a revised proof. Each final row retains the requested
status 缺乏交叉检验.

For the archival SU(3) comparison, the two-kernel left-derivative
test in [block.md](proofs/block.md) independently gives $-2$
against the printed $+2$ in the original submission. Its
subsequent correction in [PR 3081](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081)
does not transfer any points. The common-frame and infrared
issues identified in the [construction audit](../../../milestones/CONSTRUCTION_SCOPE_CURRENT.md)
must be checked separately. Use the corrected compact-group
branch for the calculations here.

## Questions to resolve before restoring any affected credit

* C08 requires an explicit empty-ratio estimate and a common
  trajectory covering moving rows.
* C07, C11, C12 and C15 require a precise account of the two
  compact widths, the fixed cap, rough fields, the zero-dimensional
  case and the step actually iterated.
* E01 and E04 require separate order-two, central and mixed tests
  and checks of the nonzero derivative at a zero coefficient.
* E03 and E05 require bounds with the actual fast center coupling
  before and after averaging, including correlated flux weights.
* B08 requires a calibration tied to physical breaking and the
  induced local mass, including the index-two coefficients.
  The small-box and full-sum issues are different.

