# Flat Wilson AP: selection for the whole fixed-cluster odd algebra

This is a comparison calculation, not an upper bound in the original interacting ensemble. Use the native quadratic flat Wilson transfer, AP thermal trace, the same small real mass cap, and a spatial torus of volume \(V=N^3\). Let \(A_x\) and \(B_y\) be bounded odd CAR operators on translated finite clusters of fixed cardinality, with global adjoint-color invariance. They can have any Wick degree allowed by their fixed supports. A genuine gauge-covariant multiplication mark after setting every link to identity has this symmetry; no assertion is being made about an electric differential mark or an unfrozen curvature source.

Expand each mark in its finite Clifford basis and Wick reorder with respect to the actual flat quasi-free AP state. Wick reordering preserves color and parity, since the covariance is color invariant and each contraction removes two fields. In Wick rank one the canonical variables are a direct sum of adjoint triplets with no color singlet. Thus every surviving Wick rank is odd and at least three. Wick's rule for individually normal-ordered words on the two slices pairs fields only across the two words, so they must have the same rank. In particular at least three separated propagators occur in each nonzero term. The bound on the sum of coefficients depends only on the two fixed supports and is bounded by a constant times the two operator norms, since the finite local Clifford matrices are orthogonal in normalized trace and the same-time covariance is uniformly bounded.

For \(\delta N\le u\le(1-\delta)N\) each canonical Majorana cross entry is bounded by
\[
 C_\delta V^{-1}e^{-c_\delta N |m|}.
\]
Indeed the flat excitation energies obey \(E(p)\ge c(|m|+|\widehat p|)\) in the cap (the corners away from zero have a uniform Wilson gap). The normalized Bogoliubov coefficients are bounded. Apply the actual AP factors \(e^{-uE}/(1+e^{-NE})\) or their reverse-arc analogues, and sum \(e^{-c\delta N|\widehat p|}\) over discrete momenta; the sum is \(O_\delta(1)\). This is the same free transfer and spectral estimate as in the onsite cubic benchmark. Wick pairing then gives
\[
 |Z^{-1}\operatorname{Tr}(T^{N-u} A_x T^u B_y)|
 \le C_{\delta,S}\|A_x\|\|B_y\| V^{-3}e^{-c_\delta N |m|}.
\]
A spatially smeared diagonal with \(L^2\)-normalized coefficients gains at most \(V\) by Cauchy–Schwarz, yielding \(V^{-2}\) in place of \(V^{-3}\). The known flat tuned cubic yields those powers in its particular channel; no generic nonzero coefficient is asserted.

A corresponding same-mark upper holds on the restricted global color-singlet flat trace: invariant marks commute with the projection, and the unnormalized separated diagonal is a nonnegative sector sum. The unrestricted partition divided by the singlet partition is bounded above by a constant, since the flat vacuum can be chosen an invariant Gaussian vacuum and the unrestricted excitation factor is bounded by the same momentum sum. This is only the global singlet flat comparison, not the original spatially local Gauss projection.

Finally for a bounded fixed-support self-adjoint odd mark the symmetric spectral gap representation of [native resonance](NATIVE_ODD_THERMAL_RESONANCE.md) applies with total mass at most its squared operator norm. On gaps at most \(K\log N/N\), the kernel is at least \(\frac12 N^{-K\min(u,N-u)/N}\). The above comparison bound at \(m=-b/\log N\) for fixed \(b>0\) implies superpolynomially small flat thermal gap mass for every fixed \(K\), both locally and with the indicated normalized spatial smear. Thus replacing one chosen flat cubic by another bounded fixed-cluster fermion-only odd composite will not cure the bare negative log-mass reference. It does not rule out interacting low-gap weight at that bare mass, which requires the original Hamiltonian.
