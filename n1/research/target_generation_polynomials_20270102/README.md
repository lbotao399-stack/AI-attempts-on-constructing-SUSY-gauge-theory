# One polynomial measurement for simultaneous generation

At each period and cutoff, form the signed sum of the real parts of the reflection forms of the approximation errors, one full form per spectator word. These use the original `bareValue` at the original bare coupling with the fitted mixture. [on_array](TargetGenerationPolynomials/Root.lean) derives the finite subspace and approximation fields on the selected array from a bound on this sum. The physical subspace still contains every projected target label.

## Which replacements are proved?

* [full and code_matrix](TargetGenerationPolynomials/Matrices.lean) identify the raw reflection form for an injected bare polynomial, including all cross terms, at each cutoff. They also identify the same reading in the differentiated array using the empty path.
* [two_sides](TargetGenerationPolynomials/TwoSides.lean) permits distinct label replacements on the two sides of a limiting Gram entry. It uses the full separated-insertion kernel. A replacement function need not commute with the field involution.
* [polynomial_iff and finite_iff](TargetGenerationPolynomials/Equivalence.lean) permit use of the reference polynomial at each target slot in the **test** of generation, with the same graded extra rows. This step uses convergence and the physical reference identity.
* [one_iff](TargetGenerationPolynomials/Trace.lean) proves equivalence with the single real sum test. The cross terms inside each error and the requirement of one common approximant are essential. No sign restriction is made on the individual finite sums.
* [physical](TargetGenerationPolynomials/Physical.lean) supplies `Readings` and `LimitData` with the other construction hypotheses. The auxiliary raw array of [the fitted test](../target_generation_seeds_20270102/README.md) can be omitted entirely.

## What remains

These equivalences specify a measurement of [Schedule generation, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#1-statement). They do not supply the interacting quantitative estimate. Its actual graded fitted columns, the fixed common sequences, separation and reference identities, projected laws, and the remaining momentum, current and short-distance data must all be verified for the construction. There is no score change.

[Proof](PROOF.md) · [Joint Lean audit](CheckGenerationPolynomials.lean) · [Receipt](RECEIPT.md)
