# Actual native periodic grid interpolation and smooth mollification

Research-only continuation of the physical four-dimensional magnetic reference and sampled Gram packages. On the literal neutral periodic step grid, integer and fractional translations give exact finite edge-energy estimates. Coordinate shifts preserve the actual unit-cube integral by product Fubini and the real one-period integral. These results combine into the four-axis translation bound, without assuming a continuum interpolant.

The proof then uses a literal one-sided compact, nonnegative normalized bump supported in [0,ell]^4. Its convolution with the periodic step vector is C², and the same-cube probability Jensen/Fubini estimate yields
  integral ||smoothStep - periodicStep||² <= 8(ell+h)² h² sum(edge energies).
The bump has the exact four-dimensional ell^-4 scaling in genuine Haar coordinates. This proves the norm-side approximation; a derivative comparison on charged patches, native overlap spectral control, and the perturbed physical graph domain remain separate. No H1/U1 or score change.

Twelve modules, 53 new audited declarations, with 367 previous declarations pinned by source hash. Independent root separate import replay under Lean 4.19.0, trust zero, standard axioms only.
