import Su2Joint.Energy

/-! A real square root for the conditional covariance factor. The retained projection and the orthogonal remainder are kept on the full fine slot space. -/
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

variable (U : Config (n*3))

def projection := (average U)ᵀ * average U

theorem projection_square : projection U * projection U = projection U := by
  rw [projection,Matrix.mul_assoc,← Matrix.mul_assoc (average U),
    ← average_transpose,average_orthogonal,Matrix.one_mul]

theorem projection_real : (projection U)ᴴ = projection U := by
  rw [projection,← average_transpose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem projection_symmetric : (projection U)ᵀ = projection U := by
  rw [projection,Matrix.transpose_mul,Matrix.transpose_transpose]

theorem projection_charge : projection U * charge = charge * projection U := by
  have ht := congrArg Matrix.transpose (average_spin U chargeSpin)
  change (average U * charge (n:=n*3))ᵀ = (charge (n:=n) * average U)ᵀ at ht
  rw [Matrix.transpose_mul,Matrix.transpose_mul,contact_transpose,contact_transpose,
    Matrix.neg_mul,Matrix.mul_neg,neg_inj] at ht
  rw [projection,Matrix.mul_assoc,charge,average_spin,← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (average U)ᵀ]
  exact congrArg (· * average U) ht.symm

def spread := ((Real.sqrt 2:ℝ):ℂ)⁻¹ • ((1 : Op (n*3)) - projection U) +
  ((Real.sqrt 3:ℝ):ℂ)⁻¹ • projection U

theorem spread_real : (spread U)ᴴ = spread U := by
  rw [spread,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_one,projection_real]
  simp only [star_inv₀,Complex.star_def,Complex.conj_ofReal]

theorem spread_symmetric : (spread U)ᵀ = spread U := by
  rw [spread,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
    Matrix.transpose_sub,Matrix.transpose_one,projection_symmetric]

theorem spread_charge : spread U * charge = charge * spread U := by
  rw [spread,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,projection_charge]

theorem spread_square : spread U * spread U =
    (1/2:ℂ) • (1 : Op (n*3)) - (1/6:ℂ) • projection U := by
  have ha : (((Real.sqrt 2:ℝ):ℂ)⁻¹)^2 = 1/2 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : (((Real.sqrt 3:ℝ):ℂ)⁻¹)^2 = 1/3 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [sq] at ha hb
  have h := projection_square U
  simp only [spread,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,h,sub_self,sub_zero,smul_zero,
    zero_add,add_zero,ha,hb]
  rw [add_sub_cancel_right,smul_smul,ha]
  module

end XuGap.Su2Construction.Joint
end
