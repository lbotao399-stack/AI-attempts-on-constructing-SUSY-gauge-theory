import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Trace
set_option maxHeartbeats 1000000

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem paired_pythagoras (u v : E) (t : ℂ) (h : ⟪u,v⟫_ℂ = 0) :
    ‖u - t • v‖^2 = ‖u‖^2 + ‖t‖^2 * ‖v‖^2 := by
  have r := @norm_sub_sq ℂ _ _ _ _ u (t • v)
  rw [inner_smul_right,h,mul_zero,map_zero,norm_smul,mul_pow] at r
  linarith

/-- Choose a unit column of the paired line on which the one exceptional
test is zero. Orthogonality survives restriction to the site's complement
so the tail bound has no extra dimensional cost. -/
theorem blind_column (u v : E) (f : E →ₗ[ℂ] ℂ) (D : E →ₗ[ℂ] E)
    (τ : ℝ) (tp : 0 ≤ τ)
    (un : ‖u‖ = 1) (vn : ‖v‖ = 1) (pair : ⟪u,v⟫_ℂ = 0)
    (restricted : ⟪D u,D v⟫_ℂ = 0)
    (ut : ‖D u‖ ≤ τ) (vt : ‖D v‖ ≤ τ) :
    ∃ a b : ℂ, ‖a • u + b • v‖ = 1 ∧ f (a • u + b • v) = 0 ∧
      ‖D (a • u + b • v)‖ ≤ τ := by
  by_cases hv : f v = 0
  · exact ⟨0,1,by simpa using And.intro vn (And.intro hv vt)⟩
  let t := f u / f v
  let w := u - t • v
  have eq : ‖w‖^2 = 1 + ‖t‖^2 := by
    simp [w,paired_pythagoras _ _ _ pair,un,vn]
  have wp : 0 < ‖w‖ := by nlinarith [norm_nonneg w,sq_nonneg ‖t‖]
  have dw : ‖D w‖ ≤ τ * ‖w‖ := by
    have h : ‖D w‖^2 ≤ (τ * ‖w‖)^2 := by
      rw [mul_pow,eq]
      simp only [w,map_sub,map_smul,paired_pythagoras _ _ _ restricted]
      have u2 := pow_le_pow_left₀ (norm_nonneg _) ut 2
      have v2 := pow_le_pow_left₀ (norm_nonneg _) vt 2
      linarith [mul_le_mul_of_nonneg_left v2 (sq_nonneg ‖t‖)]
    nlinarith [mul_nonneg tp wp.le,norm_nonneg (D w)]
  have fw : f w = 0 := by
    simp only [w,t,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]
  let c := (‖w‖ : ℂ)⁻¹
  have cn : ‖c‖ = ‖w‖⁻¹ := by
    simp [c,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨c,-(c*t),?_⟩
  rw [neg_smul,← sub_eq_add_neg,← smul_smul,← smul_sub]
  change ‖c • w‖ = 1 ∧ f (c • w) = 0 ∧ ‖D (c • w)‖ ≤ τ
  rw [map_smul,map_smul,fw,smul_zero,norm_smul,norm_smul,cn,inv_mul_cancel₀ wp.ne']
  exact ⟨rfl,rfl,(inv_mul_le_iff₀ wp).mpr (by rw [mul_comm]; exact dw)⟩

theorem tail_entry (x y z : E) (M τ : ℝ)
    (support : ⟪x,y⟫_ℂ = ⟪x,z⟫_ℂ)
    (row : ‖x‖ ≤ M) (outside : ‖z‖ ≤ τ) : ‖⟪x,y⟫_ℂ‖ ≤ M*τ := by
  rw [support]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul row outside (norm_nonneg _) ((norm_nonneg _).trans row))

#print axioms Overlap.Trace.paired_pythagoras
#print axioms Overlap.Trace.blind_column
#print axioms Overlap.Trace.tail_entry

end Overlap.Trace
