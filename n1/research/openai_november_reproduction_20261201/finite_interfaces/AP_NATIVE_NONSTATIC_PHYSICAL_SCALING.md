# Physical scaling and nonstatic odd AP survival from the same three clocks

Use the exact sharp lower annulus bound in AP_NATIVE_SHARP_GAP_ANNULUS.md with actual unmarked total K (subtract the complete original source strips). Let h_N be the actual time spacing, E=|log(λ_i/λ_j)|/h_N the physical transfer gap, and ν_N the centered positive odd-pair spectral measure, in the original signed AP vacuum units with the same declared source renormalization at every clock. Centering may be a spectral device: an odd unmarked total does not require a fractional-lattice physical read. Keep the actual spatial lattice, bare parameters and complete Hermitian odd strip.

For even K, take the existing three readings with offsets 0,q,2q and 2q<K/2. For odd K, choose odd integer q and offsets q/2,3q/2,5q/2 with 5q/2<K/2. All actual unmarked arc lengths are strictly positive integers. With X=cosh(q h_N E)−1, the original spectral clock measure for the scalar annulus moment bound is dS_N=dν_N for even K, or dS_N=cosh(q h_N E/2)dν_N for odd K. For odd K the three integrated polynomials in X are 1, 1+2X, 1+6X+4X², so the absolute first three moments are G0,(G1−G0)/2,(G2−3G1+2G0)/4. They use exactly the three genuine odd clocks. No continuum spacing assumption is buried in X.

Fix 0<E_-<E_+<∞ in physical units. Apply the sharp proof with annulus endpoints X_±=cosh(q_N h_N E_±)−1. It suffices for certification to find a rational annulus inside these endpoints and an outward signed linear minorant on the three real traces, with an absolute positive lower bound c, not merely a relative mass fraction. If q_N h_N≤Q* uniformly, the positive centered measure satisfies
\[
 \nu_N([E_-,E_+])\ge c_*,
 \qquad c_* = c/\cosh(Q^*E_+/2).
\]
For even K one can take c_*=c. For odd K this is the explicit price of undoing the fictitious midpoint reweighting, not a use of a fractional-lattice correlator. For actual unequal arcs with physical midpoint displacement s=h_N(A−B)/2, the same selected band in the genuine original reading has at least c_* since its positive weight has factor cosh(sE)≥1.

## Nonstatic two-point limit and exact real-time filter

Assume additionally that the *already included* widest reading G2 is uniformly bounded above by M and its actual physical offset s_{2,N} is uniformly ≥s_*>0. These are extra requirements on the native data, not assumptions about an interacting gap, and no other clock is needed. Then
\[
 \int e^{s_*E}\,d\nu_N\le 2M.
\]
Hence along any subsequence there is a weakly convergent subsubsequence of the finite positive centered measures; tails satisfy ν_N([R,∞))≤2M e^{-s_*R}. The kernels F_N(z)=∫cosh(zE)dν_N(E) and all derivatives converge locally uniformly on |Re z|<s_* along that subsubsequence. To see it, restrict to bounded E, where weak convergence is uniform on compact z by equicontinuity, then use sup_{E≥R}E^j e^{-ηE}→0 for each derivative and compact Re margin η. Use the original signed normalization throughout. The limit measure has ν([E_-,E_+])≥c_* by the closed-set Portmanteau bound, so F''(0)≥E_-²c_*>0. At an actual target offset sequence s_N→s with |s|<s_*, this gives convergence at the moving original clocks as well. Outside the controlled strip the finite-volume annulus lower bound still holds but no upper bound or convergence follows.

More operationally let H_N=−log(T_N/L_N)/h_N on the strictly positive transfer support. Define the odd Hermitian difference by
\[
 O_{\tau,N}=e^{i\tau H_N/2}O_Ne^{-i\tau H_N/2}
            -e^{-i\tau H_N/2}O_Ne^{i\tau H_N/2}.
\]
The choice of scalar L_N cancels exactly; any transfer-zero eigenspace is invisible because every actual unmarked arc is strictly positive. Its two-point spectral multiplier is 4sin²(τE/2). This removes every static pair, does not consume analyticity width, and works with the original complete O and its single renormalization; no additional mark or graded partition is needed for the lower certificate. For 0<τE_+≤π,
\[
 C_{O_{\tau,N}}(A,B)\ \ge\ 4\sin^2(\tau E_-/2)c_*,
 \qquad
 \tau^{-2}C_{O_{\tau,N}}(A,B)\ \ge\ \frac4{\pi^2}E_-^2c_*.
\]
The first claim follows by measuring the same original source span and applying the known multiplier on the certified band, not by claiming data for a new simulated source. A known continuous real-time convolution whose Fourier amplitude is bounded below on the annulus works identically. The exponential moment gives domination for the \(\tau\to0\) thermal two-point difference with multiplier E² even if the commutator is not operator-norm bounded.

## Exactly readable Euclidean filter at either clock parity

For a version whose centered filtered norm itself is an exact combination of two existing reads, use the formal thermal Hermitian difference i(T^{-q/2}OT^{q/2}−T^{q/2}OT^{-q/2}) on finite spectral windows. Its positive multiplier is 4sinh²(q h_N E/2). The correlation on physical arcs with midpoint displacement s is
\[
  F_N(s+q h_N)+F_N(s-q h_N)-2F_N(s).
\]
At the chosen baseline it is 2(G1−G0) for even K and G1−G0 for odd K (s=qh_N/2, and F_N is even). The lattice implements these as differences of genuine integer-clock readings, not through inverse-transfer evaluation or a coincident physical product; odd K requires no half-slice construction. For convergence of the corresponding marked forms the shifted physical offsets must remain inside the controlled strip. If q_N h_N→q_phys and inf_N(s_{2,N}−q_N h_N)>0, the filtered measures converge subsequentially on every smaller reduced strip by the same exponential moment proof; static mass is killed exactly. The bounded real-time difference above avoids this loss of width.

This is a conditional nonstatic *two-point* subsequential limit on the actual mass/coupling path if its own original native trace bounds are supplied. It does not locate that path, give an original interacting measurement, certify absolute thermal energies or prove an OS algebra/continuum construction. All exact checks in the companion script are derived spectral-clock and filter identities, not measurements.
