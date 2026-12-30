import SeaEndpoint.Result

/-! Separate changes of sign from variation inside either Wilson band. Only the latter needs a bound on the commutator with the square. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew

def pole (x : ℝ) : ℝ := if 0 < x then 1 else -1

theorem tangent_bound (t : ℝ) (ht : 0 ≤ t) :
    t^2 ≤ 1/4 + (2/9) * (t * (1+t))^2 := by
  have h := mul_nonneg (sq_nonneg (t-4/5)) (show 0 ≤ 2*t+4/5 by linarith)
  nlinarith only [h,sq_nonneg (t^2-(4/5)^2),sq_nonneg t]

theorem same_sign {x y : ℝ} (h : 1 + |x-y| ≤ |x+y|) :
    (x-y)^2 ≤ 1/4 + (2/9) * (x^2-y^2)^2 := by
  have e := tangent_bound |x-y| (abs_nonneg _)
  rw [sq_abs] at e
  apply e.trans
  rw [sq_sub_sq,mul_comm (x+y)]
  have he := mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))
  rw [← abs_mul] at he
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2/9)
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) he 2

theorem band_scalar {x y : ℝ} (hx : 1/2 ≤ |x|) (hy : 1/2 ≤ |y|)
    (bx : |x| ≤ 57/8) (by' : |y| ≤ 57/8) :
    (x-y)^2 ≤ 1/4 + (2/9) * (x^2-y^2)^2 +
      (57/8) * ((x-y) * (pole x - pole y)) := by
  have hxy : |x-y| ≤ 57/4 := (abs_sub x y).trans (by linarith)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hxy
  unfold pole
  split <;> split
  · rename_i h k
    rw [abs_of_pos h] at hx
    rw [abs_of_pos k] at hy
    rw [sub_self,mul_zero,mul_zero,add_zero]
    apply same_sign
    rw [abs_of_pos (show 0 < x+y by linarith)]
    rw [add_comm,← le_sub_iff_add_le]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rename_i h k
    nlinarith [sq_nonneg (x^2-y^2)]
  · rename_i h k
    nlinarith [sq_nonneg (x^2-y^2)]
  · rename_i h k
    rw [abs_of_nonpos (le_of_not_gt h)] at hx
    rw [abs_of_nonpos (le_of_not_gt k)] at hy
    rw [sub_self,mul_zero,mul_zero,add_zero]
    apply same_sign
    rw [abs_of_nonpos (show x+y ≤ 0 by linarith)]
    rw [add_comm,← le_sub_iff_add_le]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms XuGap.SeaHopping.pole
#print axioms XuGap.SeaHopping.tangent_bound
#print axioms XuGap.SeaHopping.same_sign
#print axioms XuGap.SeaHopping.band_scalar

end XuGap.SeaHopping
