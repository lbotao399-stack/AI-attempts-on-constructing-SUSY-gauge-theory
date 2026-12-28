import D4Bridge.SliceMean

/-! Exact cancellation of the energy scale between the spatial ball and the three Fourier widths. The original localization radius need not be positive. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
theorem ratio_volume (e : GapScale) (r : ℝ) :
    volume.real (closedBall (0:Spatial) (6*((e:ℝ)⁻¹*r))) =
      (e:ℝ)⁻¹^3 * volume.real (closedBall (0:Spatial) (6*r)) := by
  have he := inv_pos.mpr e.property.1
  have hd : Module.finrank ℝ Spatial = 3 := by simp [Spatial]
  rw [show 6*((e:ℝ)⁻¹*r) = (e:ℝ)⁻¹*(6*r) by ring,measureReal_def,
    Measure.addHaar_closedBall_mul_of_pos volume 0 he,hd,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

def ratioCost (r R : ℝ) :=
  volume.real (closedBall (0:Spatial) (6*r)) * R^3 * ∫ x, ‖spatialKernel x‖^2

theorem ratioCost_nonneg (r : ℝ) {R : ℝ} (hR : 0 < R) : 0 ≤ ratioCost r R := by
  unfold ratioCost
  positivity

theorem ratio_kernel (e : GapScale) (r : ℝ) {R τ : ℝ} (hR : 0 < R) (ht : 0 < τ) :
    volume.real (closedBall (0:Spatial) (6*((e:ℝ)⁻¹*r))) *
      (∫ x, ‖boxKernel spatialKernel (boostWidths τ (R*(τ*e))) 0 x‖^2) =
      ratioCost r R * τ^2 := by
  have he := e.property.1
  rw [boxKernel_square spatialKernel (boost_widths_pos ht (mul_pos hR (mul_pos ht he))),
    ratio_volume,ratioCost]
  change _ * (R*(τ*e)*(R*(τ*e))*(R*(τ*e)/τ) * _) = _
  field_simp
  ring

#print axioms XuGap.NativeSchwartz.ratio_volume
#print axioms XuGap.NativeSchwartz.ratioCost
#print axioms XuGap.NativeSchwartz.ratioCost_nonneg
#print axioms XuGap.NativeSchwartz.ratio_kernel
end XuGap.NativeSchwartz
