import XuGap.PolarEnergy

/-!
# Two comparisons for the absolute Wilson kernel

Use the lower bound on the actual spectrum. The second inequality
tests the error on a chosen vector, leaving the small Wilson-square
residual there instead of taking its operator norm.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S] {A : CBlock S}
local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := S))

theorem absolute_floor (ha : IsSelfAdjoint A) {c : ℝ}
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → c ≤ |r|) (v : SpinSpace S) :
    c * ‖v‖^2 ≤ realForm v (cfc (abs : ℝ → ℝ) A) := by
  let f : ℝ → ℝ := fun t => Real.sqrt (|t|-c)
  have hf : Continuous f := (continuous_abs.sub continuous_const).sqrt
  have he : cfc (abs : ℝ → ℝ) A = c • (1 : CBlock S) + star (cfc f A) * cfc f A := by
    have hb : IsSelfAdjoint (cfc f A) := IsSelfAdjoint.cfc
    rw [hb.star_eq,← cfc_mul _ _ A hf.continuousOn hf.continuousOn,
      ← Algebra.algebraMap_eq_smul_one, ← cfc_const c A ha,
      ← cfc_add A _ _ continuousOn_const (hf.mul hf).continuousOn]
    apply cfc_congr
    intro r hr
    change |r| = c + Real.sqrt (|r|-c) * Real.sqrt (|r|-c)
    rw [Real.mul_self_sqrt (sub_nonneg.mpr (h hr))]
    ring
  rw [he,realForm_add,realForm_scale,realForm_one,realForm_square]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem absolute_square (ha : IsSelfAdjoint A) :
    cfc (abs : ℝ → ℝ) A * cfc (abs : ℝ → ℝ) A = A * A := by
  rw [← cfc_mul _ _ A continuous_abs.continuousOn continuous_abs.continuousOn]
  have he : (fun t : ℝ => |t| * |t|) = fun t => t*t := by
    ext t
    rw [← sq,sq_abs,sq]
  rw [he]
  change cfc (fun x : ℝ => id x * id x) A = _
  rw [cfc_mul id id A continuousOn_id continuousOn_id,cfc_id ℝ A ha]

theorem absolute_residual (ha : IsSelfAdjoint A) (v : SpinSpace S) :
    ‖opS (1 - cfc (abs : ℝ → ℝ) A) v‖ ≤ ‖opS (1 - A*A) v‖ := by
  let B := cfc (abs : ℝ → ℝ) A
  let w := opS (1-B) v
  have hl := absolute_floor ha (fun {_} _ => abs_nonneg _) w
  rw [zero_mul] at hl
  have he : (1+B)*(1-B) = 1-A*A := by
    rw [add_mul,one_mul,mul_sub,mul_one,show B * B = A * A from absolute_square ha]
    abel
  have hc : ‖w‖^2 ≤ ‖w‖ * ‖opS (1+B) w‖ := by
    apply le_trans (b := realForm w (1+B))
    · rw [realForm_add,realForm_one]
      exact le_add_of_nonneg_right hl
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [← he,map_mul,ContinuousLinearMap.mul_apply]
  change ‖w‖ ≤ ‖opS (1+B) w‖
  by_cases hw : w = 0
  · simp [hw]
  rw [sq] at hc
  exact (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hw)).mp hc

end XuGap

#print axioms XuGap.absolute_floor
#print axioms XuGap.absolute_square
#print axioms XuGap.absolute_residual
