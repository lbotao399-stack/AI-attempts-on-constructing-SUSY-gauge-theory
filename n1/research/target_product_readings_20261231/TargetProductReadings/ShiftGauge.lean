import TargetProductReadings.ShiftOrder

/-! Polynomial majorants for finite collections of Schwartz seminorms. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem gauge_shift (P : X →L[ℝ] E) (b : TestSpace X) (hb : HasCompactSupport b)
    (s : Orders) : Grows (fun ξ => gauge s (shifted P b hb ξ)) := by
  let F (i : ℕ × ℕ) (ξ : E) := SchwartzMap.seminorm ℂ i.1 i.2 (shifted P b hb ξ)
  have hp (ξ : E) (i) (_ : i ∈ s) : 0 ≤ F i ξ := apply_nonneg _ _
  apply (grows_sum s (F := F) (fun i _ => seminorm_shift P b hb i.1 i.2)).dom
  intro ξ
  exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg (hp ξ)) fun i hi =>
    Finset.single_le_sum (hp ξ) hi

omit [InnerProductSpace ℝ E] in
theorem Grows.divConst {f : E → ℝ} (hf : Grows f) {d : ℝ} (hd : 0 < d) :
    Grows (fun ξ => f ξ / d) := by
  simpa only [div_eq_mul_inv] using hf.mul (grows_const d⁻¹) (fun _ => by positivity)

end
end TargetReconstruction.UniformOrder
