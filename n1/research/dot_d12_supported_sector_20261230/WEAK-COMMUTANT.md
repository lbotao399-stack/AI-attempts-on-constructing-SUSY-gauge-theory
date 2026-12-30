# D12: original weak commutant equations and matrix limits

Issue 305. Source: overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md (blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de), Theorem 2(c) and its proof; depends on prior CyclicMASA and ExtensionAlgebra packets.

The word product and dual are those of the original polynomial roster, not globally bounded field operators. WeakCommutes expresses the exact matrix equations on that roster. The four checked endpoints establish:

- the word read from the weak equations once the vacuum vector and original adjoint pairing on the ground domain are supplied;
- invariance under the adjoints of translations from constant cyclic matrix coefficients;
- preservation of the equations under weak matrix coefficient limits (any nontrivial filter);
- preservation under adjoints, using the actual involution of the polynomial words.

The positive/negative joint spectral measure support and Fourier uniqueness passage to constant coefficients, actual ground restriction/translation domain binding and direct integral remain upstream obligations. This is not a proof of unconditional SYM existence or mass gap and changes no grades. Compilation on the existing Lean 4.32.0 mathlib cache passed; source and olean hashes in the transcript, all endpoints use only standard axioms.
