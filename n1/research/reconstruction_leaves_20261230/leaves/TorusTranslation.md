# `TorusTranslation`

The words of the periodic lattice P do not change when all fields move by one vector of the mesh and each field by its own periods, as long as the
supports stay in the cube. Proved: `Recon.torusTranslation` (`Recon/Proof/TorusTranslation.lean`).

The nine statements are in `Recon/Stmt/Torus.lean`. The moved cover configuration is again the cover of a configuration. In the adjoint representation
the seam matrices are diagonal signs, so the gluino is relabelled with one sign for each site and color, and the normalized integral of P does not
change. A translation by whole periods turns the color by a constant matrix, which gauge invariant polynomials do not see. The mean value in A that is
subtracted is invariant by `lattice_moves_20261230`.
