import Mathlib

/-! Literal original (8.37) real tree-slice coercivity receiver.
Do not invert the ambient gauge Hessian or discard flat holonomy.
Primary source still supplies actual curl/predictor coercivity. -/
namespace XuGap.ActualStationarySliceCoercivity948
open scoped InnerProductSpace
variable {E D Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

theorem primary_slice_coercivity (curl : E →ₗ[ℝ] D) (pred : E →ₗ[ℝ] Q)
    (metric : D →ₗ[ℝ] D) (H : E →ₗ[ℝ] E) (μ κ C : ℝ)
    (hμ : 0<μ) (hκ : 0<κ) (hC : 0<C)
    (hP : ∀ v, ‖v‖^2 ≤ C*(‖curl v‖^2+‖pred v‖^2))
    (hmetric : ∀ w, μ*‖w‖^2 ≤ ⟪w,metric w⟫_ℝ)
    (hH : ∀ v, ⟪v,H v⟫_ℝ=⟪curl v,metric (curl v)⟫_ℝ+κ*‖pred v‖^2) :
    0 < min μ κ / C ∧ ∀ v, (min μ κ / C)*‖v‖^2 ≤ ⟪v,H v⟫_ℝ := by
  have hmin : 0 < min μ κ := lt_min hμ hκ
  refine ⟨div_pos hmin hC,?_⟩
  intro v
  rw [hH]
  have p : ‖v‖^2/C ≤ ‖curl v‖^2+‖pred v‖^2 := by
    apply (div_le_iff₀ hC).mpr
    simpa [mul_comm] using hP v
  calc
    _ = min μ κ * (‖v‖^2/C) := by ring
    _ ≤ min μ κ * (‖curl v‖^2+‖pred v‖^2) := mul_le_mul_of_nonneg_left p hmin.le
    _ = min μ κ * ‖curl v‖^2+min μ κ * ‖pred v‖^2 := by ring
    _ ≤ μ*‖curl v‖^2+κ*‖pred v‖^2 := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ _ := add_le_add_right (hmetric (curl v)) _

end XuGap.ActualStationarySliceCoercivity948

#print axioms XuGap.ActualStationarySliceCoercivity948.primary_slice_coercivity
