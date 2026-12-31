import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! Actual E4 radial integration. Mathlib's generalized Haar
polar measure and exact even-dimensional ball volume give
the physical 2π² factor without inventing a sphere law. -/
namespace ActualRadialIntegralLite432
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem dim_E4 : Module.finrank ℝ E4=4 := by simp [E4]

theorem ball_volume_one :
    (volume : Measure E4).real (ball (0:E4) 1)=Real.pi^2/2 := by
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even (k:=2)
    (by rw [dim_E4]) (0:E4) 1]
  have hp : 0≤Real.pi^2/2 := div_nonneg (sq_nonneg _) (by norm_num)
  norm_num [dim_E4,ENNReal.toReal_ofReal hp,hp]

theorem radial_integral (f : ℝ→ℝ) :
    (∫ x:E4,f ‖x‖)=
      2*Real.pi^2*∫ r in Ioi (0:ℝ),r^3*f r := by
  have h := integral_fun_norm_addHaar (volume : Measure E4) f
  rw [dim_E4,ball_volume_one] at h
  norm_num [nsmul_eq_mul,smul_eq_mul] at h
  linarith

theorem radial_integrable (f : ℝ→ℝ) :
    Integrable (fun x:E4=>f ‖x‖) ↔
      IntegrableOn (fun r=>r^3*f r) (Ioi 0) := by
  have h := integrable_fun_norm_addHaar (volume : Measure E4) (f:=f)
  simpa [dim_E4,smul_eq_mul] using h

end
end ActualRadialIntegralLite432

#print axioms ActualRadialIntegralLite432.ball_volume_one
#print axioms ActualRadialIntegralLite432.radial_integral
#print axioms ActualRadialIntegralLite432.radial_integrable
