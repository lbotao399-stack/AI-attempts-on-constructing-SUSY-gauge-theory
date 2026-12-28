# Smooth magnetic Landau Fourier-mode kernel in Lean

Issue #305. Human operator Li Botao; AI-assisted mathematical derivation and distinct trust-zero replay. Proof-only analytic reference supplement, not a score update.

The six modules verify twenty-seven declarations:
- Actual first-order Gaussian ODE kernel and growing adjoint kernel exclusion by L² integrability.
- Exact compact-support oscillator energy difference via whole-line integration by parts and the adjoint core norm floor.
- Explicit magnetic residue unwrapping: signed Euclidean-division equivalence, translated interval partition and norm-isometry identity.
- Unit-circle magnetic Fourier seam, exact y-derivative coefficient and Parseval, and justified x-differentiation under the integral.
- Exact complex dimension m of the smooth charged Fourier-mode coefficient kernel, via injective and surjective residue read and explicit Gaussian reconstruction.

These are analytic ingredients for the fixed smooth magnetic reference of the original #1075 route, without using a general index theorem. The remaining inverse Fourier reconstruction into smooth bundle sections and closed Hilbert operator domains, 4d tensor product kernel, complement gap after closure, actual small magnetic perturbation, native lattice interpolation, and common A/P transfer are not proved by this packet. It neither establishes physical ξ in Lean nor the unconditional mass gap.

## Replay

Use the existing `../mass_gap_formal_20261227` official Lean 4.19.0/pinned Mathlib project and run `python3 -I -B -W error verify.py`. The verifier uses an isolated temporary olean overlay and builds the six modules in dependency order at trust zero; the source and score files of the donor are unchanged. All audited declarations may depend only on standard allowed axioms. See REPLAY.txt.
