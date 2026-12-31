import TargetUniformOrder.Controls
import TargetUniformOrder.Orders

/-! Approximate one test with one probe in two weighted seminorms at once. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {K : Set X} {e : ℕ → TestSpace X} {A : ArrayForm X}

theorem neighbor (hf : OnFamily K e) {f : TestSpace X} (h : f ∈ testsOn K)
    (s t : Orders) {B C ε : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ i, B * gauge s (f - e i) < ε ∧ C * gauge t (f - e i) < ε := by
  let D := 1 + B + C
  have hp : 0 < D := by unfold D;positivity
  obtain ⟨i,hi⟩ := hf.2 f h (s ∪ t) (ε/D) (div_pos hε hp)
  have he : D * gauge (s ∪ t) (f - e i) < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp hi
  exact ⟨i,lt_of_le_of_lt (mul_le_mul (show B ≤ D by unfold D;linarith)
    (gauge_mono Finset.subset_union_left _) (apply_nonneg _ _) hp.le) he,
    lt_of_le_of_lt (mul_le_mul (show C ≤ D by unfold D;linarith)
    (gauge_mono Finset.subset_union_right _) (apply_nonneg _ _) hp.le) he⟩

theorem gauge_triangle (s : Orders) (f g : TestSpace X) :
    gauge s g ≤ gauge s f + gauge s (f - g) := by
  have hu := map_add_le_add (gauge s) f (-(f - g))
  rw [map_neg_eq_map,← sub_eq_add_neg,sub_sub_cancel] at hu
  exact hu

end
end TargetReconstruction.UniformOrder
