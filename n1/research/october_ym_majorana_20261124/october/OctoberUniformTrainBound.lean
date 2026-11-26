-- SPDX-License-Identifier: Apache-2.0
import YM.Euclid.Words
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Set
open scoped ContDiff

/-- The same derivative constants work in every convex set of separated
configurations, with no restriction on its position or diameter. -/
theorem uniform_train_bound {G : Gauge} {L : Register G} {S : Table L}
    (H : S.Hierarchy) {n : ℕ} (v : Fin n → L.Token) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ K : Set (Points n), Convex ℝ K →
      (∀ x ∈ K, spaced r x) → ∀ x ∈ K, ∀ y ∈ K,
        ‖S.read y v - S.read x v‖ ≤ C * r⁻¹ ^ A * ‖y - x‖ := by
  obtain ⟨A, C, hC, cap⟩ := H.order n (fun i => (v i).1) (fun i => (v i).2) 1
  refine ⟨A, C, hC, ?_⟩
  intro r hr hr1 K hK hsep x hx y hy
  apply hK.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => S.read z v) _ _ hx hy
  · intro z hz
    have hin := spaced_conf hr (hsep z hz)
    exact ((S.smooth_read H.smooth v).contDiffAt ((conf_open n).mem_nhds hin)).differentiableAt
      (by norm_num)
  · intro z hz
    simpa only [Table.read, norm_iteratedFDeriv_one] using cap r hr hr1 z (hsep z hz)

end YM.OctoberReview
#print axioms YM.OctoberReview.uniform_train_bound
