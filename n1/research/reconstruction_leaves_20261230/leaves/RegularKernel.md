# `RegularKernel`

A coefficient of the operator product with a small remainder can be replaced by one that is continuous and covariant under rotations.
Proved: `Recon.regularKernel` (`Recon/Proof/RegularKernel.lean`).

It is split in `Recon/Stmt/Kernel.lean`, composed in `Recon/Compose/Kernel.lean`. Fields can be put at points beside a separated word (`PointInsert`), which gives the number
(`NumberKernel`). Finitely many words read off a label at the point 0 (`SeparatingWords`), so they define a coefficient that is continuous (`SignalExists`, `PhiContinuous`).
Its mean over the rotations is bilinear and covariant (`MeanLinear`, `MeanCovariant`) and differs from the given coefficient by a power of the distance (`TurnedClose`,
`MeanClose`, `CloseAll`). So the bounds and both remainders pass to it (`GrowthPass`, `WordsPass`, `EnergyPass`).
