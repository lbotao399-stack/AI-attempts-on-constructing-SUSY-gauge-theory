import MovingLoss
import SeaWindow

/-! Closed low cut in the original spectral matrix and the centered inverse
identity on a whole height, with no division by that height. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

def spectralLow (μ : ℝ) := energyMask U (fun r => decide (r ≤ μ))

theorem low_matrix (μ : ℝ) :
    low U μ = Matrix.toEuclideanLin (spectralLow U μ) := by
  apply (basis U).toBasis.ext
  intro i
  change low U μ (basis U i) = Matrix.toEuclideanLin (spectralLow U μ) (basis U i)
  have h : (star (energyFrame U)) *ᵥ ⇑(basis U i) = Pi.single i 1 :=
    (energy_positive U).1.star_eigenvectorUnitary_mulVec i
  have g : energyFrame U *ᵥ Pi.single i 1 = ⇑(basis U i) :=
    (energy_positive U).1.eigenvectorUnitary_mulVec i
  have hmask : spectralLow U μ *ᵥ ⇑(basis U i) =
      if energy U i ≤ μ then ⇑(basis U i) else 0 := by
    unfold spectralLow energyMask spec
    rw [← Matrix.mulVec_mulVec,h,← Matrix.mulVec_mulVec,Matrix.diagonal_mulVec_single]
    change _ = if energyEigen U i ≤ μ then _ else _
    simp only [decide_eq_true_eq]
    split <;> simp [g]
  apply PiLp.ext
  intro j
  change (low U μ (basis U i)) j = (spectralLow U μ *ᵥ ⇑(basis U i)) j
  rw [hmask]
  simp only [low,regular_basis,neg_le_neg_iff]
  split <;> rfl

theorem low_bin (μ c : ℝ) :
    spectralLow U μ * heightProjection U c =
      if c^2 ≤ μ then heightProjection U c else 0 := by
  unfold spectralLow heightProjection energyMask
  rw [spec_mul _ (energyFrame_unitary_left U)]
  split
  · apply congrArg (specLinear (energyFrame U))
    funext i
    by_cases h : energyEigen U i = c^2 <;> simp [h, *]
  · refine Eq.trans (congrArg (specLinear (energyFrame U)) ?_) (map_zero _)
    funext i
    by_cases h : energyEigen U i = c^2 <;> simp [h, *]

variable (β m : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
include ha hm

theorem center_bin (c : ℝ) :
    heightProjection U c * centered U m = centered U m * heightProjection U c := by
  have hc : Commute (inverseEnergy U) (overlap U) := by
    unfold inverseEnergy
    change _ * overlap U = overlap U * _
    rw [← mul_assoc (overlap U),← actual_overlap_normal β U ha]
  have ht : Commute (heightProjection U c) (overlap U) :=
    energyMask_commutes U (fun x => decide (x=c^2)) _ hc
  have hd : heightProjection U c * (1-overlap U) = (1-overlap U) * heightProjection U c := by
    rw [mul_sub,sub_mul,mul_one,one_mul,ht.eq]
  rw [centered,← mul_assoc,hd,mul_assoc,projection_inverse β m U ha hm,mul_assoc]

theorem centered_energy (c : ℝ) (v : Slot n → ℂ) (hm' : m < 1) :
    rowSize ((v ᵥ* centered U m) ᵥ* heightProjection U c)^2 =
      (1-c^2) * rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c)^2 := by
  have h := row_conversion β m U ha hm (v ᵥ* heightProjection U c)
  rw [Matrix.vecMul_vecMul,projection_inverse β m U ha hm,← Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul v _ (centered U m),center_bin U β m ha hm,
    ← Matrix.vecMul_vecMul] at h
  have h1 := projected_inverse_norm β m U ha hm hm'.le c v
  rw [h1,mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg _)
    (mul_nonneg (show 0 ≤ 1-m^2 by nlinarith) (sq_nonneg _)))] at h
  apply mul_left_cancel₀ (show 1-m^2 ≠ 0 by nlinarith)
  linarith only [h]

theorem low_strength (μ : ℝ) (hsmall : μ ≤ 1/2) (hmμ : m^2 ≤ μ)
    (v : Slot n → ℂ) :
    rowSize (v ᵥ* spectralLow U μ)^2 ≤ 4 * μ * rowSize (v ᵥ* centered U m)^2 := by
  have hμ := (sq_nonneg m).trans hmμ
  have hm' : m < 1 := by nlinarith
  rw [← size_parseval U,← size_parseval U (v ᵥ* centered U m), mul_sum]
  apply sum_le_sum
  intro c _
  rw [Matrix.vecMul_vecMul,low_bin]
  split
  next h =>
    rw [centered_energy U β m ha hm c v hm',projected_inverse_norm β m U ha hm hm'.le,
      mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg _)
        (mul_nonneg (show 0 ≤ 1-m^2 by nlinarith) (sq_nonneg _))),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg c),mul_nonneg hμ (show 0 ≤ 1/2-c^2 by linarith)]
  next =>
    rw [Matrix.vecMul_zero, rowSize]
    simp only [Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero,Real.sqrt_zero]
    positivity

#print axioms XuGap.MovingObserver.low_matrix
#print axioms XuGap.MovingObserver.low_bin
#print axioms XuGap.MovingObserver.center_bin
#print axioms XuGap.MovingObserver.centered_energy
#print axioms XuGap.MovingObserver.low_strength

end XuGap.MovingObserver
