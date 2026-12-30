# D12: opposing spectral supports and actual Fourier uniqueness

Issue 305. Sectors Theorem 2(c), overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de. This packet closes the Fourier uniqueness step left explicit in WeakCommutant (#1874).

Represent the two complex finite spectral measures by their real and imaginary signed Jordan parts (eight finite positive measures in total). Equality of the matrix reads at x and -x separates the two real signed transforms. Mathlib's actual Measure.ext_of_charFun identifies the cross sums. Restriction to the forward support away from zero cancels the backwards parts, since the two supports intersect only at zero. The forward signed parts therefore cancel off zero; their characteristic difference is constant by the singleton integral. The aggregate theorem then uses the actual dense cyclic roster of #1874 to obtain adjoint translation invariance from the two spectral reads; it no longer assumes constancy.

Remaining upstream inputs: the original translation generator's spectral measures, supported Jordan components and actual two coefficient reads from the physical weak commutant, including the momentum sign convention. The cone intersection is passed as a set inclusion. No unconditional construction, mass-gap or grading claim.

Seven Lean 4.32 endpoints successfully compiled on the existing remote mathlib; standard axioms only. Source and olean hashes in the transcript.
