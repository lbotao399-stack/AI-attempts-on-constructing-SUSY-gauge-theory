# Atomic sector selection and its unique invariant line

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and checks.
The ambient [GoT](../gap_of_theory_20261227/README.md) theory is by Hope7Happiness and Claude Opus 5.6.
The source is [Schedule and sectors, Theorem 3(c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L95-L119),
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de.

## Result

For any positive-mass singleton in the spectral coordinates, [event](AtEvent.lean)
shows that the corresponding diagonal projection is nonzero, self-adjoint and
minimal. Its squared vacuum norm is exactly the atom's mass. Every element of the
full weak commutant acts on the projection range by its value at that point.
The assumptions are the mixed-vacuum seed, a star algebra realization of the
weak commutant with the vacuum integral, and the indicator property of the
projections. No hypothesis on the dimensions of the fibers is used.

For any projection with these intrinsic minimality properties, [unit](AtUnit.lean)
selects the unique phase-normalized smooth invariant vector parallel to the
projected vacuum. With graded locality, [line](AtEnd.lean) gives the rank-one
formula for every invariant projection restricted to that summand. In particular
all invariant vectors in the summand are multiples of the selected vector.
The proof uses the lifts of compact local polynomials on the original space and
the density of the original compact words.

These are statements inside the original Hilbert space. They leave the
construction of a restricted theory and purity on diffuse summands open. The [independent statements](AtClaim.lean) and
[entry module](AtEnd.lean) have separate dependency closures.
