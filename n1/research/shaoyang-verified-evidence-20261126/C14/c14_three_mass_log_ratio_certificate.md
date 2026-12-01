# C14: three-mass certificate for the original single-site source

This is an alternative to a second explicit marked integration **for one fully integrated dimensionless source**, not a C14 completion. Fix the same original period \(N\), number of equivalent sites \(V=N^4\), bare action, thermal seam, source convention and **gauge coupling** \(\beta\) at all three masses. Write \(t=-m\) on the original audited cap. All three original signed thermal normalizers \(Z_\beta(t_i)\) must be positive. A ratio from an absolute or restricted marginal is not an input.

From [the original local source identity](c14_complete_local_mark_pressure_variation.md), \(C=-V^{-1}\partial_t\log Z\) and \(C'(t)\le6/(1-t)^2\), so
\[
 U(t)=V^{-1}\log Z_\beta(t)-6\log(1-t),\qquad
 U'(t)=6/(1-t)-C(t),\qquad U''(t)\ge0.
\]
Let \(t_-<t_0<t_+\) and \(h_\pm=|t_\pm-t_0|\). Direct outward intervals for the original signed extensive log ratios are \(R_-=\log[Z(t_0)/Z(t_-)]\), \(R_+=\log[Z(t_+)/Z(t_0)]\). Subtract the analytic contact from each chord:
\[
 D_-=\frac{R_-/V-6\log[(1-t_0)/(1-t_-)]}{h_-},\qquad
 D_+=\frac{R_+/V-6\log[(1-t_+)/(1-t_0)]}{h_+}.
\]
Given outward bounds \(D_-\in[l_-,u_-]\), \(D_+\in[l_+,u_+]\), return
\[
 C(t_0)\in [6/(1-t_0)-u_+,\,6/(1-t_0)-l_-]\cap [0,6/(1-t_0)].
\]
Reject disjoint ordering, underlying Z ratios not certified positive (their logs may be negative) or an empty intersection; do not silently repair a mismatched convention. The left/right chord crossing only rejects certified inputs if \(l_->u_+\). If the third point lies outside the cap, use only available one-sided information plus the known source endpoints. Common mass-independent normalization cancels. Any mass-dependent reparametrization requires its exact physical source conversion at \(t_0\) after applying this original pressure test.

Write chord and certification uncertainty separately: interval midpoint gap of the two chords plus the sum of their interval radii is the raw width. Pressure precision must scale with \(Vh_\pm\) for extensive ratios; a pair of crudely normalized independent Pfaffian bounds is not automatically useful. If pointwise convex pressure limits at varying \(\beta_N\) are desired, define a common physical coordinate with affine, sign-consistent slope and explicit known subtractions; if the resulting convex pressures have a uniform error \(\eta\) and the limit derivative has modulus \(\omega\) near the comparison point, a symmetric stencil yields at most \(2\eta/h+\omega(h)\) derivative discrepancy. Neither the uniform pressure comparison nor differentiability of the limit is asserted here. Fixed \(\beta\) in each slice does not bound the derivative along a simultaneous \((\beta(t),t)\) curve.

**Status:** a method to consume real verified ratios, not an evaluated pressure or a new acceptance tier. The existing source result alone does not supply a nontrivial ratio enclosure; integrating only its pointwise bounds reproduces a correspondingly wide chord interval. Preserve the direct marked calculation if this route is not sharper for the actual source/history.

**Replay:** **python3 -I -B c14_three_mass_log_ratio_certificate.py** verifies certified chord interval propagation by exact rational data after contact correction, asymmetric masses, unequal uncertainties, and inconsistent-input rejects. It does not evaluate the original \(Z\)'s or certify an interval for an actual source.
