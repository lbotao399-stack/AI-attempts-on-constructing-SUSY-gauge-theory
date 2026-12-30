# D12: simultaneous countable field relations and dense extension

Issue 305. Original source: Sectors, Theorem 3, proof §4, paragraphs
"The fields" and "Cyclicity" (overlap_schedule_sectors_dec26.md,
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de). The source takes
countable dense sets of field labels, Schwartz test functions and group
elements and asserts that the energy-sandwiched bounded relations hold
simultaneously in almost every sector, then extends via the continuity bounds.
It also uses a countable total family of cyclic vectors in each sector.

The three Lean statements verify precisely the logical transfer once the
decomposed fields, almost-everywhere identities on the dense sets, and
continuous fiberwise extensions are supplied. The second works with
dependent target spaces rather than identifying all fibers. The third
uses the actual fiber's countable total family to determine its bounded
operator, not just scalar test coefficients. Countability and pointwise
continuity are explicit; no countable intersection of uncountably many
exceptional sets is assumed. Apply the first to product indices to combine
operator identities and energy-power levels; then apply the second to dense
product parameter sets, the third to equality of the bounded operators.

Not a proof of existence or measurable selection of the direct integral,
of Nussbaum decomposability, or of the original fields' energy bounds.
No change in scientific score or unconditional SYM existence claim.
Three independently compiled Lean 4.32 endpoints; standard axioms only.
