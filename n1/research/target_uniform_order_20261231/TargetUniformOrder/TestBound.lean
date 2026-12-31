import TargetUniformOrder.Panel
import TargetUniformOrder.Regulator

/-! Extend the finite checks to every supported test at one regulator. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [FiniteDimensional ℝ X]

theorem panel_bound {K : Set X} (hK : IsCompact K) (s : Orders) {V : ℝ}
    (hV : 0 ≤ V) (A : TestSpace X →ₗ[ℂ] ℂ)
    (hA : ∀ f, ‖A f‖ ≤ V * gauge supOrder f) {C : ℝ}
    (h : ∀ g ∈ panel hK s hV, ‖A g‖ ≤ C) :
    ∀ f ∈ testsOn K, ‖A f‖ ≤ (1 + C) * gauge (buffered s) f := by
  have h₁ (f) (hf : f ∈ testsOn K) (hg : gauge (buffered s) f ≤ 1) :
      ‖A f‖ ≤ 1 + C := by
    obtain ⟨g,he,hd⟩ := (panel_exists hK s hV).choose_spec.2 f ⟨hf,hg⟩
    have ht := (hA _).trans hd
    rw [map_sub] at ht
    exact (norm_le_norm_sub_add _ (A g)).trans (add_le_add ht (h g he))
  simpa only [div_one] using rescale hK.isClosed (first_order s) zero_lt_one A h₁

theorem panel_test {K : Set X} (hK : IsCompact K) (s : Orders)
    {V C : ℝ} (hV : 0 ≤ V) (hC : 0 ≤ C)
    (A : TestSpace X →ₗ[ℂ] ℂ) (h : ∀ f ∈ testsOn K, ‖A f‖ ≤ C * gauge s f) :
    ∀ g ∈ panel hK s hV, ‖A g‖ ≤ C := by
  intro g hg
  have hu := (panel_exists hK s hV).choose_spec.1 g hg
  have hs : gauge s g ≤ 1 :=
    (gauge_mono (show s ⊆ buffered s from Finset.subset_union_left) g).trans hu.2
  exact (h g hu.1).trans (mul_le_of_le_one_right hC hs)

end
end TargetReconstruction.UniformOrder
