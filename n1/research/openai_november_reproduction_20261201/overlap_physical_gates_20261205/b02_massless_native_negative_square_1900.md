# B02: native massless negative gauge reflection square

For every sufficiently large admissible even isotropic cutoff on the original adjoint overlap route, with \(m=0\) and \(\beta_N=4\log N\), there exists a gauge-invariant bounded positive-time gauge observable \(F_N\) with
\[
 \big\langle(\Theta F_N)F_N\big\rangle<0.
\]
The expectation includes both original antiperiodic cuts, full Wilson action, literal collar, seam Haar integration and full oriented massless Pfaffian. The assertion targets exact cutoff reflection positivity for the original regulator, not enlarged positivity for a frozen seam or a positive-mass proxy.

1. [Free Brillouin sign certificate](b02_massless_brillouin_interval_1900.md). Use the pulse \(v=(-2,5,-1,-1,-1)\). The finite AP grid converges to the integrable five-angle Hessian. Duffy sector resolution and outward estimates enclose its limiting value in \((-1.589\cdot10^{-4},-1.685\cdot10^{-5})\). [Reproduce the Bernstein ball, tensor quadrature and Gauss input checks](b02_massless_brillouin_interval_replay_1900.md). The full tensor result was \(-8.78514193\cdot10^{-5}\); a separate replay of the outward ball and input tests reproduced every domain count and weight enclosure, and an independent low-order \(n=20\) tensor run gave \(-8.92397956\cdot10^{-5}\) (diagnostic, not used for the enclosure).
2. [Massless seam pressure theorem](b02_massless_native_seam_pressure_1900.md). Two-ended localization handles the actual massless Pf, and the all-good seam restriction costs only \(o(N^3)\) in log pressure. Uniform third derivative bounds give a fixed two-background cross contrast. The Haar-integrated per-area log cross contrast remains negative at the original \(\beta_N\), producing the two-bump witness.

The weight of these bumps under physical normalization can vanish with the cutoff. The result supplies no cutoff-uniform lower bound on the magnitude of the negative expectation and does not settle positivity for a renormalized continuum class. The reviewed map and ledger are unchanged; adjoint overlap remains 52.40.
