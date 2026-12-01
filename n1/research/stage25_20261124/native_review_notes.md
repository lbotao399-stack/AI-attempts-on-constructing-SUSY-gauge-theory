# Native determinant and source review notes

**24 November 2026.** This record states the checks made by the native
determinant lane; the coordinating independent review records the
combined publication assessment.

## Source module independently checked

The reviewed source module is
[native_source_module.md](native_source_module.md). Its Pfaffian Gram bound is
correct: the determinant of the bilinear covariance matrix is bounded
by the operator norm on the top exterior power times the two Gram
norms, and taking the square root gives the claimed Pfaffian bound.
The even-subset source norm then follows from the elementary-symmetric
polynomial inequality, without summing Wick pairings individually.

The exact inverse-and-endpoint derivative formula was checked through
its ordered-partition structure. For a fixed number of internal
derivative groups, each has one anchor link; the other derivative
labels are in bounded neighborhoods. Rooting the resolvent path and
summing its successive anchors gives the stated spatial summation
factor. The assignment count `(k+2)^r` is an upper bound, so including
empty internal assignments in that count is harmless. The exponential
tree weight is paid by half the path decay and the cost of attaching
the bounded-distance labels. This verifies the analytic counting in
the source rooted norm, independently of its finite certificate.

Two wording corrections were requested and accepted: derivatives are
commuting exponential-chart derivatives, and a sum over arbitrary
extra source endpoints requires their bounded local multiplicity or
weighted density. Arbitrary finite source collections are separately
controlled by the source module's weighted sum of test-spinor norms.
Nearby-chart gap constants can be enlarged to `2M`; no global gap on
an additional physical integration domain is required.

The conditional source exponent and coarse quadratic form agree with
the existing left-source Schur identity. Neither uses an inverse of
the massless coarse operator or a division by its Pfaffian. These
estimates therefore retain source insertions that saturate its zero
modes. They do not lower-bound normalized gauge-integrated source
expectations.

## Determinant theorem review and dependencies

The coordinating lane checked the complex form and time-circle
constants, midpoint counting, Cauchy estimates, and the actual Craig
normalizations in Appendix A, formulas (144)--(152). The independent
audit lane separately checked the local complex heat comparison,
smoothing-interpolation Duhamel argument, separated holomorphic
response, and rooted/Taylor estimates.

The proof uses, and does not re-prove in full, main's native
reconstruction, real uniform gap, heat prescription, and exact
separated real two-link response. Its new work is the local complex
extension and coefficient norm for the entire fine determinant,
including the first four actual-link Taylor degrees and the nonlinear
averaging contributions. The physical admissibility threshold is
unchanged. A larger reconstruction domain is used only for the local
analytic chart; the gap there follows from bounded perturbation of
each original real background.

The auxiliary-cutoff error in the determinant note is coefficientwise
and independent of total volume. It is not asserted to be a rate in
the fully summed spatial norm. That norm is proved directly for the
fully heat-renormalized functional. The theorem treats nearby fields
within a common chart and does not identify topological components.

## Exact checks run by this lane

`verify_full_native_determinant.py` passed all eighteen independent
recursive-Pfaffian coefficients, through actual-link degree six in
three finite nonlinear-average models. The unblocked finite Dirac
operators have zero modes while the stabilized fine blocks are
invertible. In all three cases, operator degrees one through four
make a nonzero contribution to the fifth actual-link coefficient.
The nonlinear curvature-squared example has exact polynomial
`s^4+2*s^5+s^6`. The script also checks the numerical rational factors
in the form, complex-time, conjugation and Taylor estimates.

These algebraic checks test the coefficient formulas and omissions;
the volume and locality conclusions are the analytic proof. The
source module has a separate certificate maintained by its author.

## Work not reviewed by this lane

This lane did not independently audit the new Wilson physical-state
or infinite-volume arguments. No conclusion about those arguments is
included in this record. The native results themselves leave joint
gauge integration, large-field control, near-zero coarse expectations,
continuum correlation convergence and the supersymmetry algebra open.
