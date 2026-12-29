import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H]

/-- The extra low directions can only increase a Rayleigh test of the
adjoint of the selected free rows. -/
theorem restore_columns [InnerProductSpace ℂ H] (x y : H) (h : ⟪x,y⟫_ℂ = 0) : ‖x‖ ≤ ‖x+y‖ := by
  have t := @norm_add_sq ℂ _ _ _ _ x y
  rw [h,map_zero] at t
  nlinarith [norm_nonneg (x+y),sq_nonneg ‖y‖]

/-- Apply this on each selected left test flag. The lower bound on V
is only needed on the actual image, regardless of the number of
unselected columns. The perturbation has the upper window price. -/
theorem image_test [InnerProductSpace ℂ H] {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (u v : H) (V : H → F) (err : F) (σ D e : ℝ)
    (sp : 0 ≤ σ) (ortho : ⟪u,v⟫_ℂ = 0)
    (selected : σ * D / 2 * ‖x‖ ≤ ‖u‖)
    (visible : σ * ‖u+v‖ ≤ ‖V (u+v)‖)
    (small : ‖err‖ ≤ e * ‖x‖) (sep : 4*e ≤ σ^2 * D) :
    σ^2 * D / 4 * ‖x‖ ≤ ‖V (u+v) + err‖ := by
  have a := (mul_le_mul_of_nonneg_left
    (selected.trans (restore_columns _ _ ortho)) sp).trans visible
  have b := norm_sub_le (V (u+v) + err) err
  rw [add_sub_cancel_right] at b
  linarith only [a,b,small,mul_le_mul_of_nonneg_right sep (norm_nonneg x)]

/-- A full square read bounded below on the adjoint side remains
bounded below on its free adjoint block after eliminating the kernel. -/
theorem free_adjoint {E : Type*} [NormedAddCommGroup E]
    (x : E) (k l : H) (σ τ : ℝ)
    (full : σ * ‖x‖ ≤ ‖k+l‖) (removed : ‖k‖ ≤ τ * ‖x‖) :
    (σ-τ) * ‖x‖ ≤ ‖l‖ := by
  linarith only [full,removed,norm_add_le k l]

/-- Multiply the separate singular-value estimates. Keeping each
height avoids charging every selected line at the weakest one. -/
theorem image_minor {ι : Type*} (s : Finset ι)
    (z c : ι → ℝ) (σ : ℝ)
    (zp : ∀ i ∈ s, 0 ≤ z i)
    (visible : ∀ i ∈ s, σ^2 * z i / 4 ≤ c i) :
    (σ^2 / 4)^s.card * (∏ i ∈ s, z i) ≤ ∏ i ∈ s, c i := by
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    have := zp i hi
    positivity
  intro i hi
  linarith only [visible i hi]

#print axioms Overlap.Spatial.restore_columns
#print axioms Overlap.Spatial.image_test
#print axioms Overlap.Spatial.free_adjoint
#print axioms Overlap.Spatial.image_minor

end Overlap.Spatial
