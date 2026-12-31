# Fixed-profile weak-charge analytic receiver

Source mathematical application: original selected-law weak current on all Schwartz-word pairs, with actual old Operators Theorem 4(b) Eq. (9), ChargeLimits Prop. 1 Eq. (13), and NormCharges Eq. (4),(5). The target #2211 WordCharges/SectorCurrents can use this receiver after the actual field, spectrum, and Ward inputs have been identified.

The module is deliberately conditional and does not define a lattice model or construct a spectral measure. `cross_square` and `cross_density` implement the positive 2×2 spectral RN estimate in phase-aligned quadratic form; `momentum_scaling` is the exact Haar change of variable yielding one inverse power of R; `pairing_bound` and `integral_cross_receiver` bound the cross-density integral; `weak_limit` and `weak_limit_power` pass the graded Ward word equality and vanishing truncation errors to the localized current's weak limit. The latter admits the reviewed bound R^{-1+3α/2} for 0<α<2/3. Probability decomposition and current spectral density proofs are in the accompanying source mathematics, not assumed proven by Lean here.

Strict native build uses Lean 4.32.0 and Mathlib at the existing author environment. No full #2211 replay or score implication. 
