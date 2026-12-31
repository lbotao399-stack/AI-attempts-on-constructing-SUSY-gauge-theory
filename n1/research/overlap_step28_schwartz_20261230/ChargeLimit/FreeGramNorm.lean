import ChargeLimit.FreeGramFlow

/-! The current column estimate follows from the operator norm of the full clover normalization with its slot weight. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

open scoped Matrix.Norms.L2Operator

theorem scaleT_norm {Z : Normalizer} (h : Equivariant Z) (c : Bool) :
    ‖scaleT c Z‖ ≤ ‖Z‖ := by
  have hh := Matrix.l2_opNorm_mul (pack c (T c)) Z
  rw [h.second,norm_smul,mul_comm] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr (packed_ne (T_current c) (T_ne c)))

lemma combine {base a M : ℝ} (ha : 0 < a) (hm : 0 < M) (he : M = base / a)
    (δ : ℝ) :
    a^4 * M ^ ((7:ℝ)/2+2*δ) = base^4 * size M δ := by
  have hb := (eq_div_iff ha.ne').mp he
  have hp : M ^ ((7:ℝ)/2+2*δ) = M^4 * size M δ := by
    rw [size,← Real.rpow_natCast M 4,← Real.rpow_add hm]
    congr 1
    norm_num
    ring
  rw [hp,← mul_assoc,← mul_pow,mul_comm a,hb]

theorem coefficient_bound {base a M : ℝ} {Z : Normalizer} {w : ℂ}
    (ha : 0 < a) (hm : 0 < M) (he : M = base / a)
    (hz : Equivariant Z) (c : Bool)
    (hb : ‖w‖ * ‖Z‖ ≤ C * M ^ ((7:ℝ)/2+2*δ)) :
    ‖coeff a w (scaleT c Z)‖ ≤ base^4 * C * size M δ := by
  rw [coeff,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ha,mul_assoc,mul_comm ‖scaleT c Z‖]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (scaleT_norm hz c) (norm_nonneg w)).trans hb)
    (by positivity : 0 ≤ a ^ 4)).trans_eq ?_
  rw [mul_left_comm,combine ha hm he,mul_left_comm C,← mul_assoc]

end ChargeLimit.FreeGram
