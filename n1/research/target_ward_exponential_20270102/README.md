# Ordered contact corrections and reflected products

[**TargetWardExponential.from_measurements**](TargetWardExponential/Final.lean) implements the finite-list change of product in [§5, (15)–(17)](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md). It uses the [same contact coefficients](../target_contact_jets_20270102/README.md) on all ordered lists. Distinct occurrences have distinct indices even when the fields coincide. Exteriors are arbitrary, including ones of zero constant coefficient.

The change is invertible, fixes the empty word and singletons and cancels registered Ward rows. A shift of the cutoff on one column leaves exactly the omitted derivative band. Under the reflection and support hypotheses the entire reflected Gram matrix undergoes an invertible congruence. This preserves positivity in both directions, rank and the null space under the corresponding change of vectors. The support argument admits touching closed halves for smooth joint tests.

[Proof and precise hypotheses](PROOF.md) · [Lean entry and axiom queries](CheckWardExponential.lean) · [Reproduction](RECEIPT.md)

The remaining construction work includes verifying the analytic sector hypotheses and identifying the actual coupled source rows, tested columns and exterior identities on the chosen physical data. A solution to the finite algebra does not supply those measurements.
