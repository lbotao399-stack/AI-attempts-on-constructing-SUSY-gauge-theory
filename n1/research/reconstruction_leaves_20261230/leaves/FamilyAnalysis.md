# `FamilyAnalysis`

The analysis of the energy density for the sequence of volumes: the limits of the lattice data exist, they satisfy the recursion in the volume, and the logarithm of the ratio
divided by the volume goes to zero. Proved: `Recon.familyAnalysis` (`Recon/Proof/FamilyAnalysis.lean`). `AnalyticMoment` is a premise of the leaf.

It is split in `Recon/Stmt/Family.lean`, composed in `Recon/Compose/Family.lean`. Bounded holomorphic functions have a convergent subsequence, common to all volumes (`Montel`).
The ratio of the limits is analytic (`Quotient`), rarely singular (`LimitMoment`), and its derivative is the energy density (`Slopes`, `EnergyLimit`). The limits keep the
recursion in the volume outside a finite set (`Recursion`). The negative part of the energy is small for large volumes (`EnergySum`), the ratio has no zero (`NoZero`, `Positive`), and
the recursion is a contraction, so the logarithm divided by the volume goes to zero (`Vanish`).
