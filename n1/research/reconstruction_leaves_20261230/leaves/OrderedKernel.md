# `OrderedKernel`

Where the times are ordered, the limit of the correlation functions of any number of fields is a smooth function of the points.
Proved: `Recon.orderedKernel` (`Recon/Proof/OrderedKernel.lean`).
Hypotheses: the facts about the lattice (`Leaves`, of which only the bounds and reflection positivity are used), invariance under lattice translations
(`LatticeTranslation`) and across the seam of the time circle (`SeamTranslation`), and rotation of the words in the limit (`WordRotation`).

The bound of a word contains derivatives of the test functions, so smoothness does not follow from it directly. The argument:

1. *One direction.* Move the later part of a word by a time `t`. Reflection positivity makes this a contraction semigroup `T_t`, and `‖T_t^(l)‖ ≤ C(l, t)` for every `l`
   (`Contraction`, `GramG`, `TimeKernel`). The bound at large `t` that this needs is uniform in `t` (`FarBdd`, from the bound of two cells). So the word has all derivatives in `t`,
   each bounded by the same seminorm of the test functions (`TimeCut`).
2. *All directions.* A rotation keeps the order of times if it is small enough, how small depends on the points. This gives the same for four independent directions
   (`TurnCut`, `Directions`).
3. *Kernel.* Test with a cutoff times `exp(i p·x)`. The Fourier transform decays faster than any power, because the order of the seminorm does not grow with the number of derivatives
   (`CutDecay`). So the word has a smooth kernel near each point (`KernelOfDecay`), and the local kernels agree and are glued (`GlueLater`). Test functions that are products
   suffice; no nuclear theorem is used.

The statements are in `Recon/Stmt/{Smooth,TimeCut}.lean`, the composition in `Recon/Compose/Smooth.lean`.

A proof of `WordRotationO` must not use `OrderedKernel`, otherwise the two would be proved from each other.
