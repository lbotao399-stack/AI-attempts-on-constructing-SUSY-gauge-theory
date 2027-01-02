import Su2Iteration.Compose
import Su2Joint.SquareRoot

/-! The loss from the physical conditional mean and the full noise fits strictly within the original radius two. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (U : Config (n*3)) (v : Test (Slot (n*3)))

theorem spread_energy :
    len (v ᵥ* spread U) ^ 2 = (1/2:ℝ) * len v ^ 2 -
      (1/6:ℝ) * len (v ᵥ* (average U)ᵀ) ^ 2 := by
  apply Complex.ofReal_injective
  rw [matrix_energy,spread_real,spread_square,Matrix.vecMul_sub,vec_scale,vec_scale,
    Matrix.vecMul_one,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    row_energy,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,
    matrix_energy,← average_transpose,Matrix.conjTranspose_conjTranspose,projection,← average_transpose]
  push_cast
  rfl

theorem spread_length : len (v ᵥ* spread U) ≤ (Real.sqrt 2)⁻¹ * len v := by
  apply (sq_le_sq₀ (len_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (len_nonneg _))).mp
  rw [spread_energy,mul_pow,inv_pow,Real.sq_sqrt (by norm_num),← one_div]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))

theorem unit_sqrt (x : ℝ) : ‖((Real.sqrt x:ℝ):ℂ)⁻¹‖ = (Real.sqrt x)⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem backward_length : len (v ᵥ* (mean U)ᵀ) ≤ (Real.sqrt 3)⁻¹ * len v := by
  rw [mean,Matrix.transpose_smul,vec_scale,len_smul,unit_sqrt,← average_transpose]
  exact mul_le_mul_of_nonneg_left (length_adjoint _ (average_orthogonal U) v)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem forward_length (u : Test (Slot n)) : len (u ᵥ* mean U) = (Real.sqrt 3)⁻¹ * len u := by
  rw [mean,vec_scale,len_smul,unit_sqrt,length_isometry _ (average_orthogonal U)]

theorem strict_radius : (Real.sqrt 2)⁻¹ + 2 * (Real.sqrt 3)⁻¹ < 39/20 ∧ (39:ℝ)/20 < 2 := by
  have ha : (Real.sqrt 2)⁻¹ < 3/4 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hb : (Real.sqrt 3)⁻¹ < 3/5 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  constructor <;> linarith

theorem radius_two :
    len (v ᵥ* spread U) + 2 * len (v ᵥ* (mean U)ᵀ) ≤ 2 * len v := by
  have hb := mul_le_mul_of_nonneg_right (strict_radius.1.trans strict_radius.2).le (len_nonneg v)
  linarith [spread_length U v,backward_length U v]

end XuGap.Su2Construction.Joint
end
