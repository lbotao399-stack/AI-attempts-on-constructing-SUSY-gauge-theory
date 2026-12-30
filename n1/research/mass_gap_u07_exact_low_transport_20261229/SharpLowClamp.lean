import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# Limiting the correction on every input without an exceptional branch
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (c : ℝ) (W : E →ₗ[ℂ] E)

def radius : ℝ := max c ‖W.toContinuousLinearMap‖

def clamp : E →ₗ[ℂ] E := ((c / radius c W : ℝ) : ℂ) • W

variable {c} (hc : 0 < c)
include hc

theorem radius_pos : 0 < radius c W := hc.trans_le (le_max_left _ _)

theorem cap (v : E) : ‖clamp c W v‖ ≤ c * ‖v‖ := by
  have hr := radius_pos W hc
  have hv : ‖W v‖ ≤ radius c W * ‖v‖ :=
    (W.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [clamp,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hc hr)]
  refine (mul_le_mul_of_nonneg_left hv (div_pos hc hr).le).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem clamp_eq (h : ∀ x, ‖W x‖ ≤ c * ‖x‖) : clamp c W = W := by
  have hn : ‖W.toContinuousLinearMap‖ ≤ c :=
    W.toContinuousLinearMap.opNorm_le_bound hc.le h
  rw [clamp,radius,max_eq_left hn,div_self hc.ne',Complex.ofReal_one,one_smul]

theorem clamp_eq_sq (h : ∀ x, ‖W x‖^2 ≤ c^2 * ‖x‖^2) : clamp c W = W := by
  apply clamp_eq W hc
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hc.le (norm_nonneg _))
  rw [mul_pow]
  exact h x

#print axioms XuGap.SharpLow.radius
#print axioms XuGap.SharpLow.clamp
#print axioms XuGap.SharpLow.radius_pos
#print axioms XuGap.SharpLow.cap
#print axioms XuGap.SharpLow.clamp_eq
#print axioms XuGap.SharpLow.clamp_eq_sq

end XuGap.SharpLow
