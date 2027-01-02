import Su2Iteration.Levels
import Su2Block.Gauge
import Su2Block.Operators

/-! The ordered products of the actual successive transports preserve the charge and chirality. The physical factor is the inverse square root of the total subdivision. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator) (j : ℕ) (U : Config (period r j))

theorem hierarchical_real : (hierarchical r j U)ᴴ = (hierarchical r j U)ᵀ := by
  induction j with
  | zero => exact (Matrix.conjTranspose_one).trans Matrix.transpose_one.symm
  | succ j ih =>
    rw [hierarchical,Matrix.conjTranspose_mul,Matrix.transpose_mul,average_transpose,ih]

theorem hierarchical_orthogonal :
    hierarchical r j U * (hierarchical r j U)ᴴ = 1 := by
  induction j with
  | zero => change (1 : Op r.geometry.n) * (1 : Op r.geometry.n)ᴴ = 1; simp
  | succ j ih =>
    rw [hierarchical,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (average _),average_orthogonal,Matrix.one_mul,ih]

theorem hierarchical_charge :
    hierarchical r j U * (charge (n:=period r j))⁻¹ * (hierarchical r j U)ᵀ =
      (charge (n:=r.geometry.n))⁻¹ := by
  induction j with
  | zero =>
    simp [hierarchical,period,refined]
  | succ j ih =>
    rw [hierarchical,Matrix.transpose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (average _),Matrix.mul_assoc _ (average _ * _) _,average_charge,ih]

theorem hierarchical_chir :
    hierarchical r j U * chir (n:=period r j) = chir (n:=r.geometry.n) * hierarchical r j U := by
  induction j with
  | zero => simp [hierarchical,period,refined]
  | succ j ih =>
    rw [hierarchical,Matrix.mul_assoc,average_chir,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem dilation_scale :
    dilation r j U = (((Real.sqrt 3:ℝ):ℂ)^j)⁻¹ • hierarchical r j U := by
  induction j with
  | zero => rw [dilation,hierarchical,pow_zero,inv_one,one_smul]
  | succ j ih =>
    rw [dilation,hierarchical,ih,mean,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ,mul_inv]

theorem dilation_charge :
    dilation r j U * (charge (n:=period r j))⁻¹ * (dilation r j U)ᵀ =
      ((3:ℂ)^j)⁻¹ • (charge (n:=r.geometry.n))⁻¹ := by
  rw [dilation_scale,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    hierarchical_charge,smul_smul,← sq,inv_pow,← pow_mul,mul_comm j, pow_mul,← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem dilation_continuous : Continuous (dilation r j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    exact (ih.comp (path_continuous (period r j))).matrix_mul (mean_continuous (period r j))

end XuGap.Su2Construction.Block
end
