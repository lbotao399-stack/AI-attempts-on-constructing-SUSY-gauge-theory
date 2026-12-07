# B02: exact pole cancellation for the summed native kinetic link insertion

This is an ambient identity in the actual massless AP overlap ensemble at β=4 log N. It gives a genuine low-band bound for a local gauge-invariant kinetic insertion, summed over directions. It does not assert positivity of the physical temporal reflected word alone.

Let X be the original adjoint Wilson donor at M=1, X=VS the right polar decomposition with S=(X†X)^(1/2) and V unitary; D=(I+V)/2. The collar gives 0<g≤S≤C in operator order. Set B=D⁻¹−I on regular fields and E_s=1_{0<|D|≤s}. The spin part of the nearest-neighbor native stencil is the exact anti-Hermitian Wilson insertion
  J=(X−X†)/2=Σ_{μ=1}^4 J_μ,
  J_μ=γ_μ(T_μ−T_μ†)/2
with the original hopping sign if the opposite Wilson convention is used. Covariant shift T_μ includes the actual AP signs. B, D, V, E_s commute. Cyclicity of the full regulated trace—not a fixed-history exchange of directional components—gives
  Tr(J B E_s)=½ Tr[S (V−V†) B E_s]
             =2 Tr[S(1−D†D) E_s].
For a circle eigenvalue z with 0<|z|≤1, Re z=|z|² and (z−z̄)(1/z−1)=2(1−|z|²); this is the only inverse cancellation used. The trace on the last line is real and nonnegative, since it is the trace of two positive matrices. For every admitted field and s<1,
  2g(1−s²) rank(E_s) ≤ Tr(J B E_s) ≤ 2 C rank(E_s).
This also holds with any bounded nonnegative scalar spectral multiplier supported away from zero instead of E_s. One may define B as the reduced inverse minus contact on the nonzero subspace; genuine exact-zero raw two-row terms are absent since at least four zero Grassmann coordinates would need saturating.

In the original normalized μ₀ the plaquette low-mode estimate and the genuine running Gibbs curvature bound imply V_sites^-1 E₀ rank(E_s)≤C(s⁴+β⁻¹+N⁻⁴). Translation covariance, with the unitarily movable AP seam retained, identifies V_sites^-1 times the trace expectation with the expectation of one site-diagonal insertion. This therefore bounds the native sum of the four oriented, color-transported one-hop spin currents after a low-mode filter by C(s⁴+β⁻¹+N⁻⁴), although the inverse factor separately can be unbounded in that band. It is not a statement about each fixed-history site diagonal; spatial translation averaging is only after the actual gauge integral.

A local variant is exact as an operator if one changes the kinetic insertion to the symmetrically normalized polar one:
  J_pol=(X S⁻¹−S⁻¹ X†)/2=(V−V†)/2,
  P J_pol B E_s P=2 P(1−D†D)E_s P
for any site restriction P. The sign-gap gives exponentially local S⁻¹, but J_pol is not the literal nearest-neighbor J and its components are not the original reflected word. This variant is a positive benchmark, not a replacement of that word in the scoring gate.

There is also a two-row, inverse-free estimate with a single exponentially local equation-of-motion row. Take R_l=(XX†)^(1/2), and replace one bounded finite-support row v by D†R_l v=(X†+R_l)v/2. The regular two-row low-band contraction is
  u† D⁻¹ E_s D†R_l v = u† V† E_s R_l v.
For u and v with uniformly bounded coefficients on fixed sites, E₀||E_s u||²≤C(s⁴+β⁻¹+N⁻⁴). The same bound holds for E₀||E_s R_l v||²: the uniform exponential R_l kernel decomposes it into site-anchored terms, apply Minkowski in the gauge L² norm and sum the exponential envelope with the actual local count. Since E_s commutes with V†, Cauchy–Schwarz gives the same O(s⁴+β⁻¹+N⁻⁴) *absolute* low-band expectation for this two-row contraction. Charge conjugation acts locally and does not affect the bound. This dressing is a change of source and has exponential tails across a geometric cut; it does not establish an undressed positive-half result.

The pure temporal contribution is not determined by this result. In the actual spin structure one direction is AP and three are periodic, so an axis permutation moving that AP designation changes the ensemble rather than identifying its longitudinal and transverse responses. With I_μ=V_sites^-1 E₀ Re Tr(J_μ B E_s), spatial cubic symmetry reduces the missing quantity to Δ=I_4−(I_1+I_2+I_3)/3. Precisely I_4=¼ Σ I_μ+¾Δ. Thus a signed o(1) bound on this actual anisotropy would control that one *transported temporal probe*, still not all Grassmann words with independent positive-half gauge-singlet coefficients. The static temporal Fourier estimate takes a different route to a directional bound; its cancellation does not automatically survive arbitrary time variation. No score change.
