# `AverageClosed`

The average of a field over the rotations keeps the property that its variation goes to zero at short distance.
Proved: `Recon.averageClosed` (`Recon/Proof/AverageClosed.lean`).

It is split in `Recon/Stmt/Closed.lean`, composed in `Recon/Compose/Closed.lean`. A functional on a finite space of labels is bounded by finitely many matrix elements at
distance zero (`ZeroTest`), so the variation of the field is small in every coordinate (`VariationSmall`). The functional `ℓ ∘ δb 0 ∘ p`, with `p` the average, factors through
the two variations, so the average is small too (`AverageSmall`).
