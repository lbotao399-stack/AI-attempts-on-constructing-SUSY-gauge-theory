import XuGap.SharpLowPolar

/-!
# One update from the actual scaled column

A is the counting contraction, before polar normalization. The
coisometric inequality needs only a contraction. It keeps the loss
as a difference of energies, without estimating a sum of norms.
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y] (A : E →ₗ[ℂ] Y)

def missing := hidden (initial A)

theorem missing_eq (v : E) : missing A v = v - adjoint A (A v) := rfl

theorem raw_update (x : E) (y : Y) :
    adjoint A y + missing A x = x + adjoint A (y - A x) := by
  rw [missing_eq,map_sub]
  abel

variable {A} (ha : ∀ x, ‖A x‖ ≤ ‖x‖)
include ha

theorem dual_contract (y : Y) : ‖adjoint A y‖ ≤ ‖y‖ := by
  by_cases h : adjoint A y = 0
  · rw [h,norm_zero]
    exact norm_nonneg _
  have hb := (norm_inner_le_norm (𝕜 := ℂ) y (A (adjoint A y))).trans
    (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _))
  have he : ⟪adjoint A y, adjoint A y⟫_ℂ = (‖adjoint A y‖^2 : ℝ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [← adjoint_inner_left,he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),sq] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr h)

theorem update_energy (x : E) (y : Y) :
    ‖adjoint A y + missing A x‖^2 ≤ ‖y‖^2 + (‖x‖^2 - ‖A x‖^2) := by
  have he := norm_add_sq (𝕜 := ℂ) (A x) (y - A x)
  rw [add_sub_cancel] at he
  rw [raw_update,norm_add_sq (𝕜 := ℂ),adjoint_inner_right]
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) (dual_contract ha (y - A x)) 2]

theorem missing_energy (x : E) :
    ‖missing A x‖^2 ≤ ‖x‖^2 - ‖A x‖^2 := by
  have h := update_energy ha x 0
  rwa [map_zero,zero_add,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h

theorem missing_contract (x : E) : ‖missing A x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq ((missing_energy ha x).trans (sub_le_self _ (sq_nonneg _))) (norm_nonneg _)

#print axioms XuGap.SharpLow.missing
#print axioms XuGap.SharpLow.missing_eq
#print axioms XuGap.SharpLow.raw_update
#print axioms XuGap.SharpLow.dual_contract
#print axioms XuGap.SharpLow.update_energy
#print axioms XuGap.SharpLow.missing_energy
#print axioms XuGap.SharpLow.missing_contract

end XuGap.SharpLow
