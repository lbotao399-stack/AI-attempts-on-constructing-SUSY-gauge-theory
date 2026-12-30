# `PoincareAction`

The Lorentz group and the translations act on the Hilbert space of the words, with the spectrum in the forward cone.
Proved: `Recon.poincareAction` (`Recon/Proof/PoincareAction.lean`).

It is split in `Recon/Stmt/Poincare.lean`. Euclidean motions act on words as long as the times stay positive. Rotations and translations of space are unitary at
once. Translations in time and rotations in a plane with the time axis are local symmetric families of vectors, and `LocalGroup` makes a unitary group of such a family. The group
law of `SL(2, C)` then needs one relation between boosts and rotations (`RankOne`), and `Assemble` builds the representation from the decomposition `u a u'` (`KAK`).
The vectors that rotate with the time axis are followed inside a complex strip (`StripDer`, `SpinFrameExists`, `MotionFrameExists`).

## With the other leaves

Six leaves (`WordSpace`, `PoincareAction`, `RealTimeFields`, `CovariantCyclic`, `TubeContinuation`, `Swap`) are the premises
of `built_of_leaves`. So `Recon.built` (`Recon/Proof/Built.lean`) has only one premise: correlation
functions `S`, `G` with the clauses `Axioms S G o` give a theory. `Recon.latticeNodes` derives the nodes `Tie`, `FieldOperators`, `GradedLocality` and
`LorentzRestored` from `LatticeFacts P E` (the six clauses for the limits of the lattice) and `Chosen P E` (the choice that `P.limit` is this theory).
