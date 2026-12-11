# R146 independent addendum: eliminate the shell logarithm in the true site defect

D06 Issue #300 / evidence PR #303, input 5629b37c6833701d09f9aa69b63a32b11fba22be; actual Wilson–Majorana strict-mass all-AP setup, same human operator and scope as `vertical_schur146.md` §5. This sharpens its (6), not the full angular observable.

In the compatible equivariant site space, let S=H₀+A BB*≥Γ and 0≤E=I−A B_v H_v⁻¹ B_v*≤I. The actual weak identity and minimizing v_s there give S E s=H₀s+C dv_s, ∥C∥≤c, ∥dv_s∥≤√A∥E¹ᐟ²s∥. For s∈D(H₀) its right side is in L². Testing against the smooth operator core of the selfadjoint elliptic S at fixed cutoff therefore shows E s∈D(S) and yields
  ∥E s∥² ≤ 2 Γ⁻² ∥H₀s∥² + δ ⟨s,E s⟩,     δ=2c²A/Γ² .
Completing the square gives the order of nonnegative quadratic forms
  (E−δI/2)² ≤ 2 Γ⁻² H₀² + δ²I/4 .
The left is bounded; the right has form domain D(H₀). Taking the **operator-monotone square root**, not squaring a noncommuting inequality, gives
  E−δI/2 ≤ |E−δI/2| ≤ (2Γ⁻²H₀²+δ²I/4)¹ᐟ² ≤ √2 H₀/Γ + δI/2 .
The last step is scalar spectral calculus in H₀ alone. For completeness, if 0≤X≤Y in closed-form order, the positive real shifted variational identities imply (X+t)⁻¹≥(Y+t)⁻¹, hence X(X+t)⁻¹≤Y(Y+t)⁻¹. Integrating these forms against dt/(π√t) via the scalar spectral theorem gives X¹ᐟ²≤Y¹ᐟ² on the square-root form domain. This covers the unbounded H₀² right side above; the resulting inequality is a form inequality on D(H₀¹ᐟ²).

Thus on **every compatible H¹ site forcing**, without a logarithmic loss or spectral support restriction,
  ⟨s,E s⟩ ≤ 2c² A Γ⁻²∥s∥² + √2 Γ⁻¹∥ds∥² .
In particular after polarization the actual s=B₁w₁ contact deficit is bounded by the geometric mean of C A[(A/Γ²+β/Γ)∥w₁∥²+hα(w₁)/Γ] on its two reflected legs. The β/Γ factor beats the earlier β log(Γ²/A)/Γ, but the long-clock a²t² cost still prevents a physical little-o conclusion from these norms. Nothing here controls incompatible sites, full high-mode Schur feedback, or the separate angular channels.
