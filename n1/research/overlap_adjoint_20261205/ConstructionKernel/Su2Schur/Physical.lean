import Su2Schur.Density
import Su2Weighted.Majorana
import Su2Fine.Pointwise

/-! The charged covariance, response and reduced skew form use exactly the mean of the original Gaussian and the full lifted overlap matrix. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero n] {β m : ℝ} {U : Config (n*3)}

theorem augmented_physical (U : Config (n*3)) (m : ℝ) :
    augmented (majoranaMatrix U m) (mean U) = charge * lifted U m := by
  rw [augmented,precision,Matrix.mul_smul,Matrix.smul_mul,lifted_precision]

theorem physical_unit (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    IsUnit (augmented (majoranaMatrix U m) (mean U)) ∧
    ‖(augmented (majoranaMatrix U m) (mean U))⁻¹‖ ≤ 10000 := by
  rw [augmented_physical]
  have hh := all_admitted h hm (charge * lifted U m) (by simp)
  exact ⟨hh.1,hh.2.2.1⟩

theorem physical_skew_closed (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) :
    (majoranaMatrix U m)ᵀ = -majoranaMatrix U m := by
  ext i j
  have he := bg_skew_majorana β U m (as_background h) (slotOrder _ i) (slotOrder _ j)
  simpa only [orderedMatrix,Equiv.symm_apply_apply,Matrix.transpose_apply,Matrix.neg_apply] using he

omit [NeZero n] in
theorem reverse_mean (U : Config (n*3)) :
    (mean U)ᵀ * precision n = charge * (((Real.sqrt 3 : ℝ):ℂ) • (average U)ᵀ) := by
  have ht := congrArg Matrix.transpose (average_spin U chargeSpin)
  change (average U * charge)ᵀ = (charge * average U)ᵀ at ht
  rw [Matrix.transpose_mul,Matrix.transpose_mul,contact_transpose,contact_transpose,
    Matrix.neg_mul,Matrix.mul_neg,neg_inj] at ht
  have hr : (3:ℂ) * ((Real.sqrt 3:ℝ):ℂ)⁻¹ = ((Real.sqrt 3:ℝ):ℂ) := by
    rw [← div_eq_mul_inv,div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity)),← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mean,Matrix.transpose_smul,precision,Matrix.mul_smul,Matrix.smul_mul,← ht,
    smul_smul,hr,Matrix.mul_smul]

theorem response_physical (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    response (majoranaMatrix U m) (mean U) =
      ((Real.sqrt 3:ℝ):ℂ) • ((lifted U m)⁻¹ * (average U)ᵀ) := by
  rw [response,augmented_physical,reverse_mean,
    (charged_inverse _ (all_admitted h hm (lifted U m) (by simp)).1).1,
    Matrix.mul_assoc,← Matrix.mul_assoc chargeᴴ,← Matrix.star_eq_conjTranspose,
    charge_isometry,Matrix.one_mul,Matrix.mul_smul]

theorem reduced_physical (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    reduced (majoranaMatrix U m) (mean U) =
      precision n * (1 - average U * (lifted U m)⁻¹ * (average U)ᵀ) := by
  rw [reduced,response_physical h hm,Matrix.mul_assoc,mean,Matrix.smul_mul,Matrix.mul_smul (average U),
    smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)),one_smul,← Matrix.mul_assoc (average U),
    Matrix.mul_sub,Matrix.mul_one]

theorem response_bound (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    ‖response (majoranaMatrix U m) (mean U)‖ ≤ Real.sqrt 3 * 10000 := by
  rw [response_physical h hm,norm_smul,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans ?_) (Real.sqrt_nonneg _)
  rw [← average_transpose,Matrix.l2_opNorm_conjTranspose,unit_average,mul_one]
  exact (all_admitted h hm _ (by simp)).2.2.1

theorem reduced_bound (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    ‖reduced (majoranaMatrix U m) (mean U)‖ ≤ 30003 := by
  rw [reduced_physical h hm]
  have hz : ‖precision n‖ = 3 := by rw [precision,norm_smul,charge_norm,mul_one]; norm_num
  have hx := (Matrix.l2_opNorm_mul (average U * (lifted U m)⁻¹) (average U)ᵀ).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  rw [← average_transpose,Matrix.l2_opNorm_conjTranspose,unit_average,mul_one,one_mul,average_transpose] at hx
  apply (norm_mul_le _ _).trans
  rw [hz]
  have hh := norm_sub_le (1:Op n) (average U * (lifted U m)⁻¹ * (average U)ᵀ)
  rw [norm_one] at hh
  linarith [(all_admitted h hm (lifted U m) (by simp)).2.2.1]

end XuGap.Su2Construction.Schur
end
