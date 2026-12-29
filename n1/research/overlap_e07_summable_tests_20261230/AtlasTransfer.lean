import SignedGlue
import SmoothDomain

/-!
# Combine finitely many periodic lifts without a common choice of tests
-/
noncomputable section
open UnitAddTorus Finset
namespace E07.Review
variable {A U Z V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {p h : ℕ}

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 75000 in
theorem atlas_bound (s : Finset A) (z : Finset Z)
    (T : Z → A → smoothSpace p h →ₗ[ℂ] V)
    (J : Z → U → Jet p) (d : Z → A → U → ℂ)
    (C b : Z → ℝ) (hC : ∀ j ∈ z, 0 ≤ C j) (hb : ∀ j ∈ z, 0 ≤ b j)
    (hd : ∀ j u, SmoothJet (J j u))
    (bound : ∀ j ∈ z, ∀ u a, a.length ≤ h + (p+1) → ‖J j u a‖ ≤ C j)
    (sign : ∀ j ∈ z, ∀ i ∈ s, ∀ u, ‖d j i u‖ ≤ 1)
    (common : ∀ j ∈ z, ∀ x, ∑ i ∈ s, ‖T j i x‖ ≤ b j * ‖x‖) :
    ∑ i ∈ s, sSup (Set.range fun u =>
      ‖∑ j ∈ z, d j i u • T j i (smoothTest h (J j u) (hd j u))‖) ≤
      ∑ j ∈ z, b j * (C j * (2 * Real.pi)^h * (2 * 4^p)) := by
  let X := fun j u => smoothTest h (J j u) (hd j u)
  refine signed_glue s z (fun j i u => T j i (X j u)) d _ ?_ sign ?_
  · intro j hj
    apply separate_bounded s (T j) (X j) (C := C j) _ (hb j hj) (common j hj)
    intro u
    exact window_le (hC j hj) (fun a ha =>
      bound j hj u a (ha.trans (Nat.le_add_right _ _)))
  · intro j hj
    exact smooth_domain_bound s (T j) (J j) (hC j hj) (hb j hj) (hd j) (bound j hj)
      (common j hj)

#print axioms E07.Review.atlas_bound
end E07.Review
