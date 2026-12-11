# R137 — actual single-leg relative transfer equation with a thermal error bound

Original Wilson–Majorana D06 Issue #300 / evidence PR #303, human operator Renko6626. Native Dot Astra r137_virtual_charged. Input 282e837a8cb7449436079424fc75413680a8ed20, scope and calendar as instantaneous_window137.md (1)–(3) (separately reviewed); this is a corollary of its *original*, uncapped, charged endpoint correlation bound, not of a postulated Hamiltonian gap.

For each charged constituent O on its proven placement (magnetic clover, either actual electric placement, full relative odd flip, or either midpoint Haar gradient), take the same matrix of true neutral inputs ζ_i and full charged outputs χ_m. Put o_mi=<χ_m,Oζ_i>, p_i=λ_i^N/Z_phys, q_mi=λ_m/λ_i. The used norm ||u||_p²=Σ_(i phys,m adj) p_i |u_mi|² is a thermal squared-column norm with no charged denominator. The original local spin/source bounds in R113/R117/R135 and companion haar_adjoint137.md give S(0)=||o||_p²≤P(β), a fixed polynomial chosen ≥1. The R137 original open-line estimate gives
```
  S(t0)=Σ p_i q_mi^t0 |o_mi|² ≤ C exp(−c β²),
  t0=ceil(β⁷) for bosonic constituents or ceil(β³) for odd flip.
```
All mass, admissible tiling and bounded-roster hypotheses in the parent proof remain necessary. The result below is a **single charged insertion** filtered by the actual transfer, not a Poisson solve for a neutral collective source.

For 0<s<t0, ordinary Hölder on the countable positive pair measure p_i |o_mi|² gives S(s)≤S(0)^(1−s/t0) S(t0)^(s/t0). Zero total mass is trivial; otherwise absorb the fixed leading constant cofinally to get S(s)≤P(β) exp(−c' β² s/t0), also at the endpoints. This is a statement about spectral powers, not literal fractional clock insertions. In particular let τ=t0/β²=O(β⁵), improved to O(β) for the flip, and T=floor(t0/2). For any complex z with |z|≤1 define on this same spectral array
```
    B(z)_mi = (Σ_(s=0,...,T−1) (z q_mi)^s) o_mi.
```
Then **simultaneously for all z in the closed unit disk**
```
   ||B(z)||_p ≤ C sqrt(P(β))(1+τ),
   ||o − (1−z q) B(z)||_p² ≤ C polyβ exp(−c'' β²).             (P)
```
Indeed each s-term has thermal norm ≤sqrt(S(2s))≤sqrt(P(β)) exp(−c' s/τ). Triangle followed by ordinary scalar geometric summation proves the first bound. The exact polynomial identity at every eigenpair, including q=1 and z=1, is o−(1−zq) B(z)=(zq)^T o. Its squared p-norm is ≤S(2T), with 2T≥t0−1; interpolation gives the claimed exponential bound. No small-denominator division takes place at a tie. More generally for each fixed k≥0, the k-th polynomial derivative of B(z) has norm bounded by C_k sqrt(P(β))(1+τ)^(k+1), since |d^k z^s/dz^k|≤s^k for s≥k on |z|≤1 (zero when s<k), and Σ s^k exp(−c s/τ)≤C_k(1+τ)^(k+1). This is not an assertion of analytic continuation through the disk to the physical real-energy poles.

Interpretation at z=1: on the dense finite span of actual neutral eigenvectors, the matrix equation is B L_n − L_c B = (O−R)L_n with ||R||_p² superpolynomially small. Each column is an actual finite combination of bounded positive powers of L_c on Oζ_i scaled by that column's positive λ_i. The trace-weight estimate does not furnish a cutoff-uniform operator norm of B, a naked inverse L_n^-1 on arbitrary Hilbert vectors, locality of B, or bounds on products of two such B's. At z≠1 the equation has z L_c on the left. No site/midpoint mismatch, original contact replacement, summable spatial covariance or identification of the full diagonal E14 tangent with a neutral commutator is made. An actual next target is a cancellation in the **physical singlet contraction of two charged legs** using (P); the one-leg estimates cannot be multiplied as though they controlled an operator norm.

The finite geometric residual, including its tie case and scalar clock-exponent shift, is checked separately in RelativePoisson137.lean. The Python exact checks distinguish complex disk contractions from positive clock moments and test Hölder's midpoint case; the analytic uniformity in (P) uses the original Wilson estimates and the argument above.
