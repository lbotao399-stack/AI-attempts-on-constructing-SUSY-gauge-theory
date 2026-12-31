import TargetProductPeriods.RowLimits

/-! One order works for the difference, including when the constants depend on the row. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E]
  {F H : ℕ → ℕ → E → ℂ} {g h : E → ℂ}

theorem sub_weight {p q : ℕ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ξ : E) {x y : ℂ} (hx : ‖x‖ ≤ A * weight p ξ) (hy : ‖y‖ ≤ B * weight q ξ) :
    ‖x-y‖ ≤ (A+B) * weight (max p q) ξ := by
  refine (norm_sub_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [add_mul]
  unfold weight
  have e : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ e (le_max_left _ _)) ha)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ e (le_max_right _ _)) hb)

theorem sub_disk {p q : ℕ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ξ : E) {x y : ℕ → ℂ} (hx : Disk x (A * weight p ξ)) (hy : Disk y (B * weight q ξ)) :
    Disk (fun n => x n - y n) ((A+B) * weight (max p q) ξ) :=
  ⟨_,hx.cap.1.sub hy.cap.1,sub_weight ha hb ξ hx.cap.2 hy.cap.2⟩

end
end TargetReconstruction.UniformOrder
