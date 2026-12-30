# `FluxNonneg`

On each finite lattice the partition function with flux is not negative at mass zero. Proved: `Recon.fluxNonneg` (`Recon/Proof/FluxNonneg.lean`).

The sign of the Wilson operator of the flux sector is hermitian and unitary, so the overlap operator is symmetric for the charge form and its Pfaffian is real. It is not zero for
masses `0 < m ≤ 1` and it is positive at `m = 1`, so it is positive in between, and at `m = 0` it is not negative by continuity.
