import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Actual four-dimensional Euclidean Haar angular normalization,
not a freestanding numerical choice of 2π². -/
noncomputable section
open MeasureTheory Set Metric
namespace Paper.Step12SphereMeasure

abbrev E := EuclideanSpace ℝ (Fin 4)

theorem actual_area : (volume : Measure E).toSphere.real univ=2*Real.pi^2 := by
  rw [Measure.toSphere_real_apply_univ,Measure.real]
  rw [InnerProductSpace.volume_ball_of_dim_even (k:=2) (by simp) (0:E) 1]
  norm_num
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem actual_radial : (volume : Measure E).toSphere.real univ/(2*Real.pi)^4=
    1/(8*Real.pi^2) := by
  rw [actual_area]
  field_simp [Real.pi_ne_zero]
  ring

end Paper.Step12SphereMeasure
#print axioms Paper.Step12SphereMeasure.actual_area
#print axioms Paper.Step12SphereMeasure.actual_radial
