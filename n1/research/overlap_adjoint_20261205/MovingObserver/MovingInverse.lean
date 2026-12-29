import MovingFilter
import SeaFlags

/-! The row price of the omitted part. The bound holds also on the
kernel, with the original four-way physical centered and unit flags. -/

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

theorem scalar_price {h : ℝ} (hh : 0 < h) (c : ℝ) :
    (2*h)^2 * factor h (c^2)^2 ≤ c^2 := by
  have hd : 0 < c^2 + h^2 := by positivity
  rw [factor,div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hd)]
  nlinarith only [mul_nonneg (sq_nonneg c) (sq_nonneg (c^2-h^2))]

variable (β m : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (hm' : m < 1)
  {h : ℝ} (hh : 0 < h)
include ha hm hm' hh

theorem inverse_bin_price (v : Slot n → ℂ) (c : ℝ) :
    (2*h)^2 * rowSize (((v ᵥ* smooth U h) ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c)^2 ≤
    rowSize (v ᵥ* heightProjection U c)^2 := by
  have he :
      (((v ᵥ* smooth U h) ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c) =
        (factor h (c^2) : ℂ) • ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c) := by
    rw [Matrix.vecMul_vecMul,← projection_inverse β m U ha hm,← Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul v (smooth U h) _,smooth_whole,row_scalar,Matrix.vecMul_smul,
      Matrix.vecMul_vecMul,projection_inverse β m U ha hm,Matrix.vecMul_vecMul]
  have hz := sq_nonneg (rowSize ((v ᵥ* centered U m) ᵥ* heightProjection U c))
  rw [centered_energy U β m ha hm c v hm'] at hz
  rw [he,scalar_size,← mul_assoc,projected_inverse_norm β m U ha hm hm'.le c v,
    mul_pow (Real.sqrt _),Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (mul_nonneg (show 0 ≤ 1-m^2 by nlinarith) (sq_nonneg _)))]
  apply (mul_le_mul_of_nonneg_right (scalar_price hh c) (sq_nonneg _)).trans
  nlinarith only [mul_nonneg (sq_nonneg m) hz]

theorem inverse_price (v : Slot n → ℂ) :
    2*h * rowSize ((v ᵥ* smooth U h) ᵥ* (massive U m)⁻¹) ≤ rowSize v := by
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [mul_pow,← size_parseval U,← size_parseval U v,mul_sum]
  exact sum_le_sum fun c _ => inverse_bin_price U β m ha hm hm' hh v c

theorem centered_price (v : Slot n → ℂ) :
    2*h * rowSize ((v ᵥ* smooth U h) ᵥ* centered U m) ≤ rowSize v := by
  refine le_trans ?_ (inverse_price U β m ha hm hm' hh v)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_sq_le_sq _ (size_nonneg _)
  have he := disjoint_energy β U ha ((v ᵥ* smooth U h) ᵥ* (massive U m)⁻¹)
  rw [Matrix.vecMul_vecMul,center_exchange β m U ha hm] at he
  rw [← he]
  exact le_add_of_nonneg_right (sq_nonneg _)

#print axioms XuGap.MovingObserver.scalar_price
#print axioms XuGap.MovingObserver.inverse_bin_price
#print axioms XuGap.MovingObserver.inverse_price
#print axioms XuGap.MovingObserver.centered_price

end XuGap.MovingObserver
