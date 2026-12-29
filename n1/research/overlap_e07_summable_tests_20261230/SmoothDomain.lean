import SmoothWindow

/-!
# Separate suprema on the smooth domain with its order-h norm
-/
noncomputable section
open UnitAddTorus Finset
namespace E07.Review
variable {p h : ℕ} {A U V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 75000 in
theorem smooth_domain_bound (s : Finset A) (T : A → smoothSpace p h →ₗ[ℂ] V)
    (J : U → Jet p) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ u, SmoothJet (J u))
    (bound : ∀ u a, a.length ≤ h + (p+1) → ‖J u a‖ ≤ C)
    (common : ∀ x, ∑ i ∈ s, ‖T i x‖ ≤ b * ‖x‖) :
    ∑ i ∈ s, sSup (Set.range (fun u => ‖T i (smoothTest h (J u) (hd u))‖)) ≤
      b * (C * (2 * Real.pi)^h * (2 * 4^p)) := by
  exact smooth_assignment (𝕜 := ℂ) (A := A) (V := V) (X := ↥(smoothSpace p h))
    (U := U) (p := p) (K := (2 * Real.pi)^h) (C := C) s T (smoothMode h)
    (fun u => smoothTest h (J u) (hd u)) (fun u => mFourierCoeff (J u []))
    h hC (by positivity) hb common (fun u => smooth_series (hd u) hC (bound u))
    (fun u => jet_envelope (hd u _) (bound u)) (fun v => window_growth h v)

#print axioms E07.Review.smooth_domain_bound
end E07.Review
